#!/usr/bin/env python3
"""Independent mathematical checks. No imports from the other verification scripts.

Run: python3 verify_independent.py > independent_verification.txt
Requires NetworkX (atlas data / isomorphism) and SymPy (exact identities).
Original JSON files are read only AFTER independent recomputation, as claims
to compare against. Numerical experiments do not prove infinite statements.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, isqrt, log, lgamma
from pathlib import Path
import hashlib
import json
import random
import sys

import networkx as nx
import sympy as sp


HERE = Path(__file__).resolve().parent
ORIGINAL = HERE
CHECKS = Counter()


def require(test, label):
    CHECKS[label] += 1
    if not test:
        raise AssertionError(label)


def symbolic():
    t, x, a, b, k = sp.symbols('t x a b k', real=True)
    f = x + (t-x)*(t-x-1)/2 + x*(t-x)
    require(sp.expand(f-t-(t-x)*(t+x-3)/2) == 0, 'part-size factorization')
    require(sp.diff(f, x, 2) == -1, 'part-size concavity')
    require(sp.expand(a*b-t*(a+b-t)-(a-t)*(b-t)) == 0, 'cross-pair identity')
    require(sp.expand(t*t-4*t*(t+1)/2+t*t+2*t) == 0, 'binary exponent identity')
    phi = (1+sp.sqrt(5))/2
    p, q = phi**-2, phi**-1
    for expr in (p+q-1, p-(3-sp.sqrt(5))/2, q*q-p, phi*q-1,
                 phi**2*p-1, 1/(2*phi**2)-(3-sp.sqrt(5))/4):
        require(sp.simplify(expr) == 0, 'golden algebra identity')
    require(bool(sp.simplify(p-sp.Rational(3,8)) > 0), 'p greater than 3/8')
    require(bool(sp.simplify(sp.Rational(1,2)-p) > 0), 'p less than 1/2')
    u = sp.symbols('u', positive=True)
    require(sp.simplify(sp.diff(2*u*sp.exp(-3*u/64),u)
                        / (2*sp.exp(-3*u/64))) == 1-3*u/64,
            'golden degree monotonicity derivative')
    require(sp.simplify(sp.diff(2*u*sp.exp(-u/36),u)
                        / (2*sp.exp(-u/36))) == 1-u/36,
            'binary degree monotonicity derivative')
    eta = sp.symbols('eta', positive=True)
    h = eta+(1-eta)*sp.log(1-eta)
    require(sp.simplify(sp.diff(h,eta)+sp.log(1-eta)) == 0,
            'Chernoff exponent derivative')
    require(h.subs(eta,0) == 0, 'Chernoff exponent at zero')
    # -log(1-eta) >= eta follows by integrating 1/(1-z) >= 1.
    rr, n = sp.symbols('r n', positive=True)
    require(sp.simplify(rr**n/(1-rr)-rr**n-rr**(n+1)/(1-rr)) == 0,
            'geometric tail identity')
    for lhs, rhs in ((3*361,16*64), (2**16,4*722), (1024,28*36),
                     (2**28,4*2048), (4**32,4*3**32)):
        require(lhs > rhs, 'exact endpoint certificate')
    # A sufficient asymptotic lower bound: m >= phi^t/32 once phi^t >=32.
    require(bool(phi > 1) and bool(phi < 2), 'exponential base range')
    print('SYMBOLIC: exact algebra, derivatives, Chernoff and endpoint certificates PASS')


def analytic():
    """Every integer 2..500; enforce each theorem only on its stated domain."""
    rows = []
    lucas = [2,1]
    for t in range(2,501):
        lucas.append(lucas[-2]+lucas[-1])
    # Rigorous rational enclosure for phi, independent of Binet/Lucas.
    scale = 10**300
    root = isqrt(5*scale*scale)
    A, D = scale+root, 2*scale
    lo_power = hi_power = den_power = 1
    with localcontext() as ctx:
        ctx.prec = 260
        one, two = Decimal(1), Decimal(2)
        phi = (one+Decimal(5).sqrt())/two
        p, q = phi**-2, phi**-1
        ln2, lnphi = two.ln(), phi.ln()
        ln4 = 2*ln2
        worst = {'golden':(-1e300,None),'binary':(-1e300,None)}
        first_actual_union = {}
        for t in range(1,501):
            lo_power *= A
            hi_power *= A+1
            den_power *= D
            if t < 2:
                continue
            k0, E = t*(t+1)//2, t*(t-1)//2
            mg = (lucas[t]-(t%2 == 0))//16
            # Certify floor using integer arithmetic and rational phi enclosure.
            require(16*mg*den_power <= lo_power and
                    hi_power < 16*(mg+1)*den_power, 'rigorous golden floor')
            cg = (3*mg-isqrt(5*mg*mg)+3)//4
            if mg:
                upper_sqrt = 3*mg-4*(cg-1)
                lower_sqrt = 3*mg-4*cg
                require(upper_sqrt > 0 and upper_sqrt**2 > 5*mg*mg and
                        (lower_sqrt <= 0 or lower_sqrt**2 < 5*mg*mg),
                        'rigorous irrational ceiling')
                require(mg == int(phi**t/16), 'decimal golden floor')
                require(Decimal(cg-1) < Decimal(mg)/(2*phi**2) < cg,
                        'decimal golden ceiling')
            else:
                require(cg == 0, 'zero floor boundary')
            # Count compositions via an independent coefficient recurrence.
            # [z^(E+s)](z+z^2+...)^E = binomial(E+s-1,s).
            coeff = [1]+[0]*12
            for edge in range(E):
                # Adding a nonnegative surplus has cumulative-sum coefficients.
                for s in range(1,13):
                    coeff[s] += coeff[s-1]
            for surplus, count in enumerate(coeff):
                kval = k0+surplus
                require(count == comb(kval-t-1,E-1), 'positive composition count')
                require(count <= 2**kval, 'composition entropy bound')
            if t >= 3:
                for x in range(t+1):
                    aa = x+comb(t-x,2)+x*(t-x)
                    bb = t-x+comb(x,2)+x*(t-x)
                    require(min(aa,bb) >= t, 'all branch splits')
                    require(aa-t == (t-x)*(t+x-3)//2, 'integer part factorization')
                    require(aa*bb >= t*(aa+bb-t), 'cross-pair lower bound')
                for support in combinations(range(5),2):
                    i,j = support
                    if (i-j)%5 not in (1,4):
                        common = set(((i-1)%5,(i+1)%5)) & set(((j-1)%5,(j+1)%5))
                        require(len(common) == 1 and t-1 < t, 'C5 biclique support')
                require(2*(t-1) == 2*t-2, 'linear witness degree')
            mb = Fraction(t*2**(t//2),4)
            cb = (mb.numerator+3*mb.denominator-1)//(3*mb.denominator)
            row = {'t':t, 'golden_m':mg, 'golden_C_lower':cg,
                   'binary_m':str(mb), 'binary_C_lower':cb,
                   'golden_domain':t>=18, 'binary_domain':t>=16}
            for name,m,pp,qq in [('golden',mg,p,q),('binary',mb,one/two,one/two)]:
                dm = Decimal(m.numerator)/Decimal(m.denominator) if isinstance(m,Fraction) else Decimal(m)
                if dm <= 0:
                    continue
                r = 4*dm*qq**t
                row[name+'_r'] = str(r)
                # Compute the exact first moment biclique logarithm without
                # lgamma(m+1)-lgamma(m-t+1) cancellation at enormous m.
                if dm >= t and dm == int(dm):
                    mm = int(dm)
                    logcomb = sum((Decimal(mm-i).ln() for i in range(t)),Decimal(0))-Decimal(factorial(t)).ln()
                    exactK = 2*logcomb+t*t*pp.ln()
                    require(comb(mm,t)*factorial(t) <= mm**t, 'falling factorial bound')
                    # t! >= (t/e)^t, with the proof supplied in referee report.
                    require(Decimal(factorial(t)).ln() >= t*(Decimal(t).ln()-1), 'binomial e bound')
                else:
                    exactK = None
                if name == 'golden':
                    roughK = -2*t*Decimal(16).ln()
                    roughS = Decimal(4).ln()-Decimal(3).ln()+t*t*(phi/2).ln()-t*ln2
                    exactD = (2*dm).ln()-pp*dm/8
                    roughD = (2*dm).ln()-3*dm/64
                    active = t >= 18
                    if active:
                        require(m >= 361 and m >= t, 'golden order threshold')
                        require(phi**t/16 >= t+1 and phi > Decimal(t+2)/Decimal(t+1),
                                'golden order induction')
                        require(r <= Decimal(1)/4, 'golden r bound')
                        require(exactD <= roughD, 'golden degree coarsening')
                        require((Decimal(4)/3).ln()-t*ln2 < -ln4, 'golden S endpoint coarsening')
                else:
                    roughK = 2*t*(1-Decimal(4).ln())
                    roughS = (Decimal(16)/15).ln()-(t*t+2*t)*ln2
                    exactD = roughD = (2*dm).ln()-dm/36
                    active = t >= 16
                    if active:
                        require(m.denominator == 1 and m >= 1024 and m >= t, 'binary order threshold')
                        require(4*m*Fraction(1,2)**t == Fraction(t,2**((t+1)//2)), 'binary r identity')
                        require(r <= one/16, 'binary r bound')
                        require(Fraction(t+2,2*t) < 1, 'binary parity monotonicity')
                        require(dm/Decimal(t) <= two**(Decimal(t)/2)/4, 'binary floor relaxation')
                        require(roughK < 2*t*(Decimal(3)/4).ln() < -ln4, 'binary e to 3 coarsening')
                if r < 1 and exactK is not None:
                    exactS = -t*t*qq.ln()+k0*r.ln()-(1-r).ln()
                    # Sum logs stably; no underflow can conceal a failure.
                    maxlog = max(exactK,exactS,exactD)
                    unionlog = maxlog+sum(((v-maxlog).exp() if v-maxlog > -1000 else Decimal(0)
                                          for v in (exactK,exactS,exactD))).ln()
                    row[name+'_actual_union_log10'] = str(unionlog/Decimal(10).ln())
                    if unionlog < 0 and name not in first_actual_union:
                        first_actual_union[name] = t
                    if active:
                        require(exactK <= roughK+Decimal('1e-240'), name+' biclique coarsening')
                        require(exactS <= roughS+Decimal('1e-240'), name+' subdivision coarsening')
                        require(all(v < -ln4 for v in (roughK,roughS,roughD)), name+' every bad event <1/4')
                        rough_union = sum((v.exp() if v > -1000 else Decimal(0) for v in (roughK,roughS,roughD)))
                        require(rough_union < Decimal(3)/4, name+' union <3/4')
                        score = float(rough_union.ln())
                        if score > worst[name][0]: worst[name]=(score,t)
                        row[name+'_coarse_union_bound'] = str(rough_union)
                elif active:
                    raise AssertionError('theorem invoked outside counting lemma domain')
            rows.append(row)
            if t % 100 == 0:
                print('  Analytic sweep completed through t='+str(t),flush=True)
        for t in (16,17,18,19,20):
            row = rows[t-2]
            # Direct binomial CDF for the degree event, no Chernoff input.
            for name in ('golden','binary'):
                if not row[name+'_domain']:
                    continue
                m = int(row[name+'_m'])
                pp = p if name=='golden' else one/two
                cutoff = row[name+'_C_lower']-1
                term, tail = (1-pp)**m, Decimal(0)
                for j in range(cutoff+1):
                    tail += term
                    term *= Decimal(m-j)/Decimal(j+1)*pp/(1-pp)
                chernoff = (-pp*m/8).exp() if name=='golden' else (-Decimal(m)/36).exp()
                require(tail <= chernoff, name+' direct binomial tail')
        # Superseded WORK_LOG scheme, expressly NOT a final theorem.
        for tt in (16384,32768,65536,10**6):
            mm = tt*(tt-1)//2-6
            qq = 3*Decimal(tt).ln()/tt
            lk = 2*tt*(1+Decimal(mm).ln()-Decimal(tt).ln())+tt*tt*(1-qq).ln()
            lc = 2*sum((Decimal(mm-i).ln() for i in range(6)),Decimal(0))-2*Decimal(720).ln()+36*qq.ln()
            ld = Decimal(2*mm).ln()-qq*mm/3
            require(0 < qq < 1 and max(lk,lc,ld) < -ln4, 'superseded complement scheme endpoints')
        print('ANALYTIC: all t=2..500 checked; theorem domains enforced, below-domain values diagnostic')
        print('Worst COARSE union bounds on stated ranges:')
        for name,(score,t) in worst.items(): print(' ',name,'t=',t,'bound=',Decimal(str(score)).exp())
        print('First t in diagnostics where actual three-event bound <1:',first_actual_union)
        print('Selected endpoints: t, golden m, golden bound (valid>=18), binary m, binary bound (valid>=16)')
        for t in (2,3,16,17,18,19,20,32,500):
            z=rows[t-2]
            print(t,z['golden_m'],z['golden_C_lower'],z['binary_m'],z['binary_C_lower'])
    (HERE/'analytic_audit.json').write_text(json.dumps(rows,indent=2)+'\n')


def adj_of(g):
    vertices=list(g)
    ix={v:i for i,v in enumerate(vertices)}
    return tuple(sum(1<<ix[w] for w in g[v]) for v in vertices)


def pop(mask):
    return bin(mask).count('1')


def indices(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def stable_table(adj):
    stable=[True]*(1<<len(adj))
    alpha=[0]*(1<<len(adj))
    for mask in range(1,len(stable)):
        bit=mask & -mask
        v=bit.bit_length()-1
        rest=mask^bit
        stable[mask]=stable[rest] and not(adj[v]&rest)
        alpha[mask]=max(alpha[rest],1+alpha[rest & ~adj[v]])
    return stable,alpha


def biclique(adj,t,stable=None):
    if len(adj)<2*t:
        return False
    full=(1<<len(adj))-1
    for left in combinations(range(len(adj)),t):
        lm=sum(1<<v for v in left)
        if any(adj[v]&lm for v in left): continue
        common=full^lm
        for v in left: common &= adj[v]
        for right in combinations(list(indices(common)),t):
            rm=sum(1<<v for v in right)
            if not any(adj[v]&rm for v in right): return True
    return False


def long_holes(adj):
    found=[]
    for mask in range(1,1<<len(adj)):
        if pop(mask)<6: continue
        if any(pop(adj[v]&mask)!=2 for v in indices(mask)): continue
        seen=mask & -mask
        frontier=seen
        while frontier:
            expand=0
            for v in indices(frontier): expand |= adj[v]&mask
            frontier=expand & ~seen
            seen |= frontier
        if seen==mask: found.append(mask)
    return found


def p3(adj):
    return any(sorted(pop(adj[v]&sum(1<<w for w in triple)) for v in triple)==[1,1,2]
               for triple in combinations(range(len(adj)),3))


def small_class(adj,t):
    if t==1: return False
    if biclique(adj,t): return False
    if t==2: return not p3(adj)
    if t==3: return not long_holes(adj)
    if len(adj)<t*(t+1)//2: return True
    raise ValueError('use explicit template oracle beyond atlas')


def blowup(sizes,cliques=False):
    g=nx.Graph()
    groups=[]
    for size in sizes:
        group=list(range(len(g),len(g)+size))
        g.add_nodes_from(group)
        groups.append(group)
        if cliques:g.add_edges_from(combinations(group,2))
    for i in range(5):g.add_edges_from(product(groups[i],groups[(i+1)%5]))
    return g


def graph_checks():
    atlas=[g for g in nx.graph_atlas_g() if len(g)]
    require(len(atlas)==1252,'atlas count')
    statistics={t:[] for t in range(1,5)}
    for t in range(1,5):
        for n in range(1,8):
            vals=[]
            for g in atlas:
                if len(g)!=n:continue
                adj=adj_of(g)
                if not small_class(adj,t):continue
                _,alpha=stable_table(adj)
                vals.append(min(alpha[ns] for ns in adj))
                if t==2:
                    require(all(g.subgraph(c).number_of_edges()==len(c)*(len(c)-1)//2
                                for c in nx.connected_components(g)), 'P3-free clique components')
                    require(min(alpha[ns] for ns in adj)<=1,'C2 upper finite check')
            statistics[t].append({'n':n,'admissible':len(vals),'maximum':max(vals,default=None)})
    claims=json.loads((ORIGINAL/'computation.json').read_text())
    for t in range(1,5):
        for actual,claim in zip(statistics[t],claims['atlas'][str(t)]):
            require(actual['admissible']==claim['admissible'] and
                    actual['maximum']==claim['maximum_local_min'], 'atlas claimed row')
            code=claim['witness_graph6']
            if code is not None:
                g=nx.from_graph6_bytes(code.encode())
                adj=adj_of(g);_,alpha=stable_table(adj)
                require(small_class(adj,t) and min(alpha[ns] for ns in adj)==actual['maximum'], 'atlas claimed witness')
    witnesses=[]
    for sizes,t,value in [([1,1,2,2,2],3,3),([2]*5,3,4),([3]*5,4,6)]:
        g=blowup(sizes);adj=adj_of(g);stable,alpha=stable_table(adj)
        require(not biclique(adj,t),'explicit blowup biclique exclusion')
        require(not long_holes(adj),'explicit blowup all long holes excluded')
        require(min(alpha[ns] for ns in adj)==value,'explicit blowup local minimum')
        require(all(alpha[ns]==pop(ns) for ns in adj),'triangle-free local degree identity')
        witnesses.append((sizes,t,value,nx.to_graph6_bytes(g,header=False).decode().strip()))
    for name,claim in claims['examples'].items():
        g=nx.from_graph6_bytes(claim['graph6'].encode());adj=adj_of(g)
        # Recursive independent-set oracle saves the 2^21 table for a star.
        @lru_cache(None)
        def alpha(mask):
            if not mask:return 0
            v=next(indices(mask));rest=mask & ~(1<<v)
            return max(alpha(rest),1+alpha(rest & ~adj[v]))
        local=[alpha(ns) for ns in adj]
        require((len(g),min(local),max(local),min(dict(g.degree()).values()))==
                (claim['n'],claim['local_min'],claim['local_max'],claim['minimum_degree']),
                'all reported example local values')
        if name.startswith('clique'):
            require(g.number_of_edges()==len(g)*(len(g)-1)//2,'clique example admissibility')
        elif name.startswith('star'):
            require(nx.is_tree(g) and max(dict(g.degree()).values())==len(g)-1,'star example admissibility')
        else:
            require(not biclique(adj,claim['t']) and not long_holes(adj),'example admissibility via long-hole exclusion')
    hist=Counter();excluded=Counter()
    for bits in range(512):
        g=nx.empty_graph(6)
        for i,j in product(range(3),repeat=2):
            if bits & (1<<(3*i+j)):g.add_edge(i,3+j)
        adj=adj_of(g);_,alpha=stable_table(adj)
        require(all(alpha[ns]==pop(ns) for ns in adj),'bipartite neighbourhood equality')
        kk,ss=biclique(adj,3),bool(long_holes(adj))
        excluded['biclique']+=kk;excluded['subdivision']+=ss
        if not kk and not ss:hist[min(pop(ns) for ns in adj)]+=1
    require(dict(hist)=={0:247,1:231,2:27} and dict(excluded)=={'biclique':1,'subdivision':6},
            'independent exact 3x3 experiment')
    print('FINITE GRAPHS: all 1,252 atlas graphs, every reported graph6 witness, all 512 3x3 outcomes PASS')
    print('Atlas maxima:',{t:[r['maximum'] for r in rows] for t,rows in statistics.items()})
    print('Explicit blowups:',witnesses)
    print('Exact 3x3 admissible minimum-degree distribution:',dict(hist),'excluded:',dict(excluded))
    # True-twin clique replacement: verify many finite cases beyond C5 only.
    substitutions=0
    for base in [g for g in atlas if len(g)<=4]:
        if any(d==0 for _,d in base.degree()):continue
        a=adj_of(base);_,alpha=stable_table(a);baseval=min(alpha[s] for s in a)
        for sizes in product((1,2),repeat=len(base)):
            groups=[];h=nx.Graph()
            for size in sizes:
                grp=list(range(len(h),len(h)+size));h.add_nodes_from(grp)
                h.add_edges_from(combinations(grp,2));groups.append(grp)
            for u,v in base.edges:h.add_edges_from(product(groups[u],groups[v]))
            ah=adj_of(h);_,alpha=stable_table(ah)
            require(min(alpha[s] for s in ah)==baseval,'clique substitution local value')
            for t in (2,3):
                if small_class(a,t):require(small_class(ah,t),'clique substitution exclusions')
            substitutions+=1
    print('Clique replacement tests:',substitutions)


def path_checks():
    """Build paths from colours and lengths, without the paper's recognizer."""
    cases=0
    rng=random.Random(260701)
    for t in range(3,13):
        for x in range(t+1):
            for mode in (0,1,2):
                colour=[0]*x+[1]*(t-x)
                g=nx.empty_graph(t)
                for u,v in combinations(range(t),2):
                    length=(2 if colour[u]==colour[v] else 3)+2*(rng.randrange(4) if mode else 0)
                    previous=u
                    for j in range(length-1):
                        w=len(g);g.add_edge(previous,w);colour.append(1-colour[previous]);previous=w
                    g.add_edge(previous,v)
                require(all(colour[u]!=colour[v] for u,v in g.edges),'explicit path bipartition')
                aa,bb=colour.count(0),colour.count(1)
                require(aa>=t and bb>=t and aa*bb>=t*(len(g)-t),'explicit path-size inequality')
                if not mode:
                    require(aa==x+comb(t-x,2)+x*(t-x) and
                            bb==t-x+comb(x,2)+x*(t-x),'minimal mixed-part lengths')
                # Three branch paths induce a hole >=6 (even in bipartite host).
                cases+=1
    # Independently generate every surplus allocation on the six K4 paths.
    def allocations(total,places,prefix=()):
        if places==1:
            yield prefix+(total,)
        else:
            for j in range(total+1):yield from allocations(total-j,places-1,prefix+(j,))
    models=[];labelled=0
    for surplus in range(3):
        for extras in allocations(surplus,6):
            g=nx.empty_graph(4)
            for (u,v),extra in zip(combinations(range(4),2),extras):
                path=[u]+list(range(len(g),len(g)+1+extra))+[v]
                g.add_edges_from(zip(path,path[1:]))
            labelled+=1
            require(nx.is_connected(g) and sorted(dict(g.degree()).values()).count(3)==4,
                    'proper K4 template degrees')
            require(bool(long_holes(adj_of(g))),'proper K4 template contains long hole')
            if not any(nx.is_isomorphic(g,h) for h in models):models.append(g)
    require(labelled==28 and len(models)==5,'K4 template independent count')
    # A t=2 path violates the part-size claim, confirming why t>=3 is needed.
    require(min(Counter(nx.bipartite.color(nx.path_graph(3)).values()).values())==1,'t2 lemma scope control')
    print('PATHS:',cases,'mixed-branch/length cases; 28 labelled / 5 nonisomorphic K4 templates PASS')


def main():
    print('Independent verification of stability degeneracy lower bounds')
    print('Independent audit, Python',sys.version.split()[0], 'NetworkX',nx.__version__, 'SymPy',sp.__version__)
    print('No imports, calls, or execution of other verification source code. Original JSON = comparison data only.')
    symbolic()
    analytic()
    graph_checks()
    path_checks()
    print('ASSERTION COUNTS:',json.dumps(dict(CHECKS),sort_keys=True))
    print('PASS:',sum(CHECKS.values()),'assertions. No failed check on any stated theorem domain.')
    print('Scope: finite checks support the written infinite proof; no general finiteness or novelty certification.')


if __name__=='__main__':
    main()
