#set document(title: "Triangle covers in split graphs via maximum exterior packings", author: ("Yilong Meng", "Kailin Liu"), keywords: ("split graphs", "triangle packings", "triangle covers", "Tuza's conjecture", "graph cuts", "Lean 4"))
#set page(paper: "a4", margin: (top: 24mm, bottom: 24mm, x: 29mm), numbering: "1",
  header: context if counter(page).get().first() > 1 {
    set text(size: 9pt,fill: rgb("495665"))
    smallcaps[Triangle covers in split graphs] 
    h(1fr)
    [17 December 2026]
    v(-3pt)
    line(length:100%, stroke:0.45pt+rgb("adbdc5"))
  })
#set text(font:"Libertinus Serif", size:11.8pt, lang:"en")
#set par(justify:true,leading:0.70em,spacing:0.96em)
#set math.equation(numbering: none)
#show heading.where(level:1): it => block(above:1.25em,below:0.75em)[#text(size:15pt,weight:"bold")[#it.body]]
#show raw: set text(size:9pt)
#let eq(n,body) = block(width:100%,above:0.84em,below:0.84em, grid(columns:(1fr,auto,1fr),[],align(center,body),align(right+horizon,[(#n)])))
#let end = box(width:1fr,align(right)[$square.stroked$])
#let label(body) = text(weight:"bold",body)
#let ink=rgb("224654")
#let tag(t) = text(size:9pt,fill:ink,weight:"bold",tracking:0.65pt)[#upper(t)]
#let gap=0.45em
#let proof = emph[Proof.]
#let qed = $square.stroked$
#let refno(x) = box[\[#x\]]
#align(center)[
#text(weight:"bold",size:20pt)[Triangle covers in split graphs via\
maximum exterior packings]
#v(1.8pt)
#text(size:13pt)[Yilong Meng #h(0.7em) and #h(0.7em) Kailin Liu]
#v(-2pt)
#text(size:10.6pt)[Central South University of Forestry and Technology (CSUFT)\
Changsha, Hunan, China]
]
#v(0.1em)
#set par(leading:0.62em,spacing:0.79em)
#block(inset:(x:1em))[
#set text(size:10.6pt)
*Abstract.* Fix a clique of order $n$ in a split partition. Let $h$ be the maximum size of an edge-disjoint packing of triangles meeting the independent part. We bound the triangle covering number in terms of $n$ and $h$ alone. A matching lemma relates the expected loss across a random cut to the number of vertices one must discard so that each remaining pair can be missed by some maximum matching. It gives a saving of order $h^(5/6)$ over the elementary residual cut bound. A second argument yields an explicit two-inequality test with a sharp lower cutoff of five for a prescribed packing. We also prove Tuza's inequality if $64h<=4n^2+n$ or if the residual graph has at least $sqrt(3)n^2/4$ edges. Lean 4 verifies both criteria and the sharp cutoff. The formal proof of the power bound assumes one deterministic matching lemma.
]
= 1. Results
All graphs are finite, simple and undirected. Write $G$ with a specified partition into a clique $K$ and an independent set $I$. Put $n=|K|$ and $q=binom(n,2)$. A cover is a set of edges meeting every triangle. Write $tau$ for its minimum size and $nu$ for the maximum number of pairwise edge-disjoint triangles. Tuza #refno(1) conjectured $tau <= 2 nu$. Call a triangle meeting $I$ exterior. Let $h$ be the maximum number of pairwise edge-disjoint exterior triangles and set $m=q-h$.

*Theorem 1.* For every such partition,
#eq(1, $ tau <= q/2 + (3h)/2 - (h/108)^(5/6). $)
For example, if a packing has size $k=h+r$, it suffices for $tau <= 2k$ that $m/2 - 2r <= (h/108)^(5/6)$. When $h$ is proportional to $n^2$, the saving in (1) has order $n^(5/3)$. The constant is chosen for simplicity.

*Theorem 2.* Let $n >= 5$ and $k$ be a nonnegative integer. Then
#eq(2, $ 12(k-h) >= n(n-4), quad 4k >= n(n-3) quad ==> quad tau <= 2k. $)
If $k$ is the size of a supplied packing, this gives $tau <= 2k <= 2 nu$. The packing need not be maximum or extend an exterior optimum. With the hypotheses unchanged, five is the least valid starting order for this statement. This sharpness concerns the specified budget.

Threshold graphs are covered by Bonamy et al. #refno(2). For unrestricted neighbourhoods, Traverso Gianini #refno(3) treats small and sufficiently large clique orders. We address the numerical cost of a cover and make no claim to resolve Tuza's conjecture for all split graphs.

*Proof strategy.* An unused pair of neighbours at one host can force another host to give up a base when its matching is changed. Counting these pairs gives a discount in the first cover and controls the cost of the second. We maximize their number among exterior optima. Sections 3–4 use the flexibility of local maximum matchings. Sections 5–6 use pairs in no request triangle. Sections 7–10 give density criteria and examples.

#pagebreak()
#set par(leading:0.70em,spacing:0.96em)
= 2. Two ways to pay for a cut
For $i in I$ let $X_i$ be its neighbourhood. An exterior triangle with vertex $i$ uses a clique edge, called its base, and two spokes incident with $i$. An exterior packing is equivalently a family of matchings $M_i$ on $X_i$ with disjoint base sets. The matching condition prevents repeated spokes, and distinct bases prevent all other collisions.

Fix a maximum family. Write $p_i=|M_i|$, $B=union.big_i M_i$, $F=K_n - B$ and $U_i=X_i without V(M_i)$. Thus $sum_i p_i=|B|=h$ and $F$ has $m$ edges. A vertex of $I$ is also called a host. The graph of requested pairs on $K$ has edge set $D$ given by
$ D = union.big_i binom(U_i,2), quad t=|D|, quad t_i=|M_i inter D|. $
We identify an edge set with its graph. A host requests every pair in its unmatched set. Since a base in $D without B$ could be added, $D subset.eq B$ and $sum_i t_i=t$. Call the unique host using a base its owner.

*Lemma 3 (transfer).* For a cut of $K$, let $c_F$ count internal edges of $F$ and let $mu_i$ be the matching number of the crossing part of $F[X_i]$. Then
#eq(3, $ tau <= h+c_F+sum_i mu_i, quad mu_i <= p_i-t_i. $)
#proof Buy $B$ and the internal edges of $F$. The remaining bases form a bipartite graph, so all clique triangles have been hit. At each host take the spokes given by a minimum vertex cover of the crossing graph. König's theorem gives the first bound, as in #refno(3), Appendix B.4.

For the second bound fix one owner $i$. Transfer each of its $t_i$ requested bases to any host requesting it. The bases being moved form a matching. Their endpoints are free at the recipients, even if one host receives several. Now replacing the remaining matching at $i$ by a crossing matching in $F[X_i]$ cannot increase the total size. This argument is repeated separately for each owner with the original $F$ and cut. #qed

A balanced random cut has expected internal count at most $(n-1)m/(2n)$ for $n>=2$. Indeed the probability is $(n-1)/(2n)$ for odd $n$ and $(n-2)/(2(n-1))$ for even $n$. Hence
#eq(4, $ tau+t <= 2h+floor(((n-1)m)/(2n)). $)
A second option is to buy all internal edges of $K$ and pay only for the remaining exterior triangles. At a host one may buy the spokes to either colour class of $X_i$. One may also buy some crossing bases once for all hosts. Both options are instances of the exact reduction of Zeng #refno(4), Lemma 1. Our task is to relate their costs by the same exterior packing.

*Comparison with a fixed cut.* The first bound in (3), optimized over cuts, can be better than (4). The use of $t$ is that it certifies a simultaneous discount for every cut, including a cut selected for an unrelated purpose. In particular the elementary bound $tau<=2h+m/2$ follows by ignoring the discount and using independent signs. Theorem 1 improves this scalar estimate whenever $h>0$. One can always take the minimum with $q$ by buying the entire clique.

#pagebreak()

#set text(size:11pt)
#set par(leading:0.56em,spacing:0.70em)
= 3. A matching lemma for a random cut
Give vertices independent uniform signs. For a graph $J$ of matching number $p$, let $delta$ be $p$ minus the expected matching number of its crossing subgraph. Say two distinct vertices are _jointly exposable_ if some maximum matching of $J$ misses both.

*Lemma 4.* There is a set of at most $p+441 delta^2$ vertices outside which every pair is jointly exposable. Different pairs may use different maximum matchings.

#proof Use the canonical Gallai–Edmonds decomposition #refno(5). There is a set $A$ such that the odd components of $J-A$ are factor-critical, the even ones have perfect matchings and $p=|A|+sum_C floor(|C|/2)$, with $C$ running through the components. Here $|C|$ counts vertices. For nonempty $Z subset.eq A$ the set $N(Z)$ of adjacent odd components has size at least $|Z|+1$. Indeed $A$ is matched into distinct odd components in every maximum matching and each odd component can miss this assignment in some maximum matching.

Take all inclusion-maximal nonempty $Z_j$ of surplus $|N(Z_j)|-|Z_j|=1$. Two such sets cannot intersect, since submodularity of surplus would give surplus one for their union. If disjoint, they cannot have a common neighbour, since the union would again have surplus one. Group $Z_j$ with the vertices of $N(Z_j)$ to form an odd set $W_j$ of size at least three. Also take each remaining nonsingleton component as its own group.

Outside $A$ and these groups only singleton odd components remain. Removing any two of them from the bipartite assignment graph preserves Hall's condition. A set of surplus one lies in some $Z_j$ and loses no neighbour. All other nonempty sets can lose two. Match $A$ accordingly. Inside each assigned odd component delete the assigned endpoint and match perfectly. Take near-perfect matchings in the other odd components and perfect matchings in the even ones. This exposes the specified pair.

*Deterministic accounting.* Put $B_0=A without union.big_j Z_j$. The disjoint groups $W$ satisfy $p=|B_0|+sum_W floor(|W|/2)$, since $Z_j$ absorbs $|Z_j|+1$ odd components. For any matching $Q$, put $d=p-|Q|$. Let $a$ count its edges inside $A$, $b$ its unmatched vertices of $A$ and $ell_C=floor(|C|/2)-|Q inter binom(C,2)|$. Counting the edges incident with $A$ gives $d=a+b+sum_C ell_C$.

Every edge of $Q$ outside group interiors meets $B_0$, lies inside $A$, or goes from $A$ to an even component. There are at most $|B_0|+a+2sum_(C " even")ell_C<=|B_0|+2d$ such edges. Hence
#eq("M", $ sum_W (floor(|W|/2) - |Q inter binom(W,2)|) <= 3d. $)

For a maximum crossing matching $Q$, the absolute sign sum of a group is bounded by the number of vertices not matched internally. Its excess over parity is therefore at most twice the corresponding summand of (M). The expected total excess is at most $6delta$.

For $w>=2$ independent signs the expected excess is at least $2sqrt(w)/7$ by the calculation below. Thus $sum_W sqrt(|W|)<=21delta$, and the groups contain at most $441delta^2$ vertices. Add $A$, of size at most $p$. #qed

*Sign calculation.* Let $A_w$ be the expected absolute sum of $w$ fair signs, $P_w$ the probability of a tie. Conditioning on the last sign gives $A_(w+1)=A_w+P_w$. For even $w$, writing $s=sum_i X_i$,
$ sum_i (|s|-|s-X_i|)= |s|-w bold(1)_(s=0). $
The expectation on the left vanishes for positive even $w$ since $P_(w-1)=0$. Thus $A_w=w P_w$. Starting at $A_2=1$, the recurrence gives $2A_w^2>=w+(w mod 2)$ for $w>=2$. Indeed an even step multiplies the square by $(1+1/w)^2$, and an odd step leaves it unchanged. For odd $w>=5$ we have $(sqrt((w+1)/2)-1)/sqrt(w)>=2/7$. The ratio increases since the derivative of $sqrt((1+u^2)/2)-u$ is negative for $u=1/sqrt(w)>0$. At $w=3$ use $A_3=3/2$. Even orders follow directly.


#pagebreak()
#set text(size:11.8pt)
#set par(leading:0.70em,spacing:0.96em)
= 4. Proof of the power bound
The quadratic dependence in Lemma 4 has the right order. In $K_(2p)$ no pair can be missed by a maximum matching, so at least $2p-1$ vertices must be discarded. The crossing deficit is the expected absolute sign sum divided by two, of order $sqrt(p)$ by the sign calculation and Cauchy–Schwarz. This observation concerns the lemma alone.

#emph[Proof of Theorem 1.] Among maximum exterior packings choose one maximizing $t$. Set
$ y=q/2 + (3h)/2 - tau, quad H_i=F[X_i] union M_i. $
The matching number of $H_i$ is $p_i$ by replacement at $i$. For independent fair signs let $delta_i$ be its expected crossing deficit as in Lemma 4. The number $mu_i$ in (3) is at most the crossing matching number of $H_i$. Thus (3) with $bold(E)c_F=m/2$ gives both
#eq(5, $ t <= y, quad sum_i delta_i <= y. $)

*Protecting requests.* For each edge of $D$ choose one host requesting it. Let $L_i subset.eq U_i$ consist of the endpoints assigned in this way to $i$ and put $l_i=|L_i|$. Thus $sum_i l_i <= 2t$. The graph $J_i=H_i-L_i$ still contains $M_i$ and has matching number $p_i$. Its expected deficit is at most $delta_i+l_i$, since a deletion destroys at most one edge of any given matching.

Every pair jointly exposable in $J_i$ belongs to $D$. Indeed replacing $M_i$ by the witnessing maximum matching preserves every old request at its chosen host. A new pair outside $D$ would increase $t$. By Lemma 4 and inclusion of $L_i$, some subset of $X_i$ of size at most
#eq(6, $ p_i + l_i + 441(delta_i+l_i)^2 $)
meets every pair in $X_i$ outside $D$.

*A second cut.* Fix an integer $L>=1$. Give the vertices of $D$-degree at least $L$ a common fair sign. Give all other vertices independent fair signs, independent also of the common sign. Buy internal clique edges and all of $D$. At most $2t/L$ vertices share the prescribed sign. The expected cost is at most $q/2+t^2/L^2+t$, since only pairs within this block increase the expected internal count.

If $|U_i|>L$, its vertices all share the prescribed sign. Spokes to the opposite class then cost at most $p_i$ in expectation. Otherwise spokes to the smaller class cost at most $p_i+L/2$. We may always use (6) instead. The excess over $h$ for all spokes is at most
$ sum_i (l_i+min(L/2,441(delta_i+l_i)^2)) <= 2y+45sqrt(L)y $
by the geometric mean bound and (5). Consequently
$ h/2 <= 4y + y^2/L^2 + 45sqrt(L)y. $
For $y>=1$ take $L=floor(y^(2/5))>=y^(2/5)/2$ to obtain $h<=106y^(6/5)$. If $y<1$, then $t=0$, so each $|U_i|<=1$ and independent signs give $tau<=q/2+h$. Now $y>=h/2$ and $h<=1$, so $h<=108y^(6/5)$ also in this case. This proves (1). #qed


#pagebreak()
= 5. A finite estimate with a second maximum
*Proposition 5.* For $n>=2$ take any maximum exterior packing maximizing $t=|D|$. For its residual graph $F$ put $beta=min_c c_F$. Then $tau+t<=2h+beta$ by Lemma 3. The same $t$ satisfies (4) and
#eq(7, $ 4tau+n <= 2q+4h+(t-1)^2+1. $)
Here the square equals one when $t=0$.

#proof Make each nonsingleton component of $D$ monochromatic, independently choosing its fair sign. Pair the isolated vertices arbitrarily, giving each pair opposite signs with independent fair orientation. Any unpaired vertex gets a separate fair sign. Let $s$ count isolates and let $w_j$ be the nonsingleton component orders. Put $R=sum_j (w_j-1)$. The expected number of internal clique edges is
$ 1/2 (q+sum_j binom(w_j,2)-floor(s/2)). $
For $|U_i|<=1$ take spokes to the smaller class at cost at most $p_i$. Otherwise $U_i$ lies in one component. Take spokes opposite its sign. Each matched vertex is either in that component or has probability one half of being opposite. This costs at most $p_i$ in expectation. If the combined expected saving in spokes is at least $z$, then
#eq(8, $ 4tau+n <= 2q+4h+(R+1)^2+1-4z. $)
Indeed $2sum_j binom(w_j,2)-2floor(s/2)+n=sum_j w_j^2+(s mod 2)$ and $sum_j w_j^2 <= (R+1)^2$ by merging positive summands of $R$.

*Edges outside triangles.* Call an edge thin if in no triangle of $D$. A host requesting such an edge has just its two endpoints unmatched. For a fixed owner transfer all its thin edges as in Lemma 3. The only requests that can disappear at recipients are the transferred edges, now requested by the source. The new request graph therefore contains $D$, hence equals it by maximality of $t$. If an edge moved, the enlarged unmatched set at the source is a clique of $D$ containing a thin edge. Its size is two. Thus this owner was fully matched and owned exactly one thin edge. Buying spokes opposite that edge's component saves at least one in expectation, since its endpoints are inside the component.

Let $b'$ count edges lying in triangles of $D$. If $b'=0$, take $R<=t$ and $z=t$ in (8). If $b'>=4$, two distinct triangles allow two deletions preserving the components. Delete from each triangle an edge outside the other. Thus $R<=t-2$, which suffices with $z=0$.

Otherwise $b'=3$ and $R<=t-1$. For $t>=6$, the thin edges give $4z>=4(t-3)>=2t-1$. For $t<=5$ transfer _all_ requested edges of a fixed owner. Their number $t_i$ satisfies $binom(|U_i|+2t_i,2)<=t$ by the secondary maximum. Thus every owner with $t_i>0$ has $t_i=1$ and $|U_i|<=1$. Spokes opposite the owned edge's component now cost at most $(2p_i+1-2)/2$. The $t$ owners save at least $t/2$ together. In every case (8) gives (7). #qed

*Baseline for comparison.* Taking all isolates independently and using no spoke saving gives $4tau<=2q+4h+t(t+1)$, since $2sum_j binom(w_j,2)<=R(R+1)$. With (4) this gives the earlier test $x=0$ or $b+x(x-1)<0$ in the notation below.

#pagebreak()
= 6. A scalar test and the exact starting order
Let $n>=2$, $k>=h$ and $r=k-h$. Define
$ x=max(0, floor(((n-1)m)/(2n))-2r), quad b=4m-2q-8r-4. $
*Corollary 6.* Each of the following alternatives suffices for $tau<=2k$,
#eq(9, $ x=0 quad "or" quad E:=b+max(1,(x-2)^2)+1-n<0. $)
#proof A failure implies $tau>=2k+1$, so (4) gives $t+1<=x$. Now $(t-1)^2<=max(1,(x-2)^2)$, including $t=0$. Substituting the lower bound on $tau$ in (7) gives $E>=0$. #qed

#emph[Proof of Theorem 2.] Suppose (2) holds on the left. Its first inequality forces $k>=h$. It suffices to consider $x>=1$. With $m=q-k+r$ we get
$ 4m <= n(n+1)+4r, quad b=n(n-1)-4k-4r-4. $
Substitute this upper bound on $m$ in $x<=(n-1)m/(2n)-2r$. Using $12r>=n(n-4)$ gives
$ x <= (n^2-1)/8 - ((3n+1)r)/(2n) <= (11n+1)/24, quad
b <= (-n^2+10n-12)/3. $
Since $max(1,(x-2)^2)<=x^2$, we obtain
$ E <= (-71n^2+1366n-1727)/576. $
The numerator is $-143$ at $n=18$ and strictly decreasing thereafter. For the remaining orders both $b$ and $x$ are nonincreasing in $k$ and $r$ separately. Increasing $r$ by one raises the floor term by at most one. The maximum in (9) is nondecreasing on the positive integers. Use $k_0=ceil(n(n-3)/4)$ and $r_0=ceil(n(n-4)/12)$, whether attainable together or not.
#v(0.15em)
#align(center)[
#set text(size:9.8pt)
#table(columns:(auto,)+ (1fr,)*13,inset:(x:1.5pt,y:3.5pt),align:center,
  stroke:none,fill:(_,y)=>if y==0 or y==5 {rgb("e7f0f2")},
[$n$], [$5$], [$6$], [$7$], [$8$], [$9$], [$10$], [$11$], [$12$], [$13$], [$14$], [$15$], [$16$], [$17$],
[$k_0$], [$3$], [$5$], [$7$], [$10$], [$14$], [$18$], [$22$], [$27$], [$33$], [$39$], [$45$], [$52$], [$60$],
[$r_0$], [$1$], [$1$], [$2$], [$3$], [$4$], [$5$], [$7$], [$8$], [$10$], [$12$], [$14$], [$16$], [$19$],
[$x_0$], [$1$], [$2$], [$2$], [$3$], [$3$], [$4$], [$4$], [$5$], [$5$], [$5$], [$6$], [$7$], [$6$],
[$b_0$], [$0$], [$2$], [$2$], [$0$], [$-4$], [$-6$], [$-10$], [$-12$], [$-20$], [$-26$], [$-30$], [$-36$], [$-48$],
[$E_0$], [$-3$], [$-2$], [$-3$], [$-6$], [$-11$], [$-11$], [$-16$], [$-14$], [$-23$], [$-30$], [$-28$], [$-26$], [$-48$],
)
]
Every entry on the last line is negative. This proves the implication. #qed

*Sharpness.* Take a clique on $0,1,2,3$ with one host adjacent to $0,1,2$. Then $n=4$ and $h=k=1$ for a single exterior triangle. Both tests in (2) hold with equality. Two edges hitting the four clique triangles would have to be opposite clique edges. They cannot hit all three exterior triangles. The three bases inside $0,1,2$ do hit all triangles, so $tau=3$. One may pack the exterior triangle on base $01$ and the clique triangle $023$. Since a clique of order four packs at most one triangle, $nu=2$. Thus $2k<tau<=2nu$.

*Which improvement is needed?* With no secondary choice, using $R<=t$ and $z=0$ in (8) gives the weaker obstruction $b+x^2+1-n>=0$. At the corner $n=6$ this left side equals one. A saving on the spokes is therefore relevant even at very small orders. The Lean proof applies the last owner estimate of Section 5 to every maximum packing when failure would force $t<=5$ for all of them.


#pagebreak()
= 7. Two all-order density tests
For an arbitrary simple graph $F$ of order $n$ and size $m$ write $rho$ for its triangle packing number, $beta$ for the least number of edges whose deletion makes it bipartite, $T$ for the number of triangles and $S=sum_v d(v)^2$. Thus $beta$ is the minimum number of internal edges over two-colourings. We allow an empty class.

*Theorem A.* For $0<=p<=1$,
#eq("A", $ n beta <= n m - p S + 6p^2 T. $)
Consequently $S>=sqrt(3)n m$ implies $beta<=2rho$. In particular it suffices that $16m^2>=3n^4$.

#proof We may suppose $n>=1$. Choose a uniform vertex $v$. Form one side of a cut by taking each neighbour of $v$ independently with probability $p$. The expected number of crossing edges, conditional on $v$, is
$ p sum_(u in N(v)) d(u) - 2p^2 e(F[N(v)]). $
The subtracted term removes the two contributions of each edge with both endpoints selected. Summing over $v$ gives $p S-6p^2 T$. Some cut attains at least the average. This proves (A).

Label vertices bijectively modulo $n$. Triangles with the same label sum form a packing, since their third vertices coincide if they share an edge. Thus $T<=n rho$. Taking $p=1/sqrt(3)$ gives
$ n beta + S/sqrt(3) <= n m + 2T. $
The degree criterion follows. The density criterion uses $n S>=4m^2$ by Cauchy–Schwarz. The empty graph satisfies the conclusion directly. #qed

*Application to a split partition.* Take $F$ to be the residual graph of any maximum exterior packing. A packing in $F$ extends the chosen family, so $h+rho<=nu$. By Lemma 3, $tau<=2h+beta$. Hence either condition of Theorem A on this $F$ gives $tau<=2nu$. In particular a sufficient condition on the partition alone is
$ h <= (2-sqrt(3))/4 n^2 - n/2. $

*Theorem B.* For every split partition,
#eq("B", $ 64h<=4n^2+n quad ==> quad tau<=2nu. $)
The right side of the corresponding threshold for $h$ exceeds that of Theorem A for positive integral $n<=114$ and is smaller for $n>=115$, before integer rounding. We will prove (B) using the information about requests in Proposition 5. In residual terms its hypothesis is $64m+33n>=28n^2$.

*Context.* The case $p=1$ of (A) is the neighbourhood cut in the proof of Sudakov #refno(8), Lemma 2.3. The coefficient at $p=1/sqrt(3)$ makes the triangle term agree with the elementary packing bound. We give a finite sampling refinement in Section 9.

#pagebreak()

#set text(size:11.45pt)
#set par(leading:0.65em,spacing:0.80em)
= 8. Proof of Theorem B
Assume $n>=2$, as smaller cliques give no triangles. Fix one maximum exterior packing maximizing $t=|D|$. Use its $F$, $beta$ and $t$ throughout. Suppose $tau>=2nu+1$. Put
$ r=nu-h, quad x=t+1, quad z=m-4r, quad d=7n^2-16m=16h+8n-n^2. $
Proposition 5 gives $x+2r<=beta$ by $2nu+1+t<=tau+t<=2h+beta$. By (4), $1<=x<=z/2-m/(2n)$. Hence $z>0$. A common-neighbour count gives $S<=n m+3T<=n m+3n r$. Combining with $4m^2<=n S$ gives $3n^2z<=m d$. By the hypothesis and (7),
#eq("C", $ 0<d<=33n/4, quad 48z<=7d-d^2/n^2, quad (n^2+d)/8+3<=2z+(x-2)^2. $)

*Bounding the requests for $n>=28$.* If the minimum degree in $F$ exceeds $n/2$, a maximum matching covers all but at most one vertex. Indeed two unmatched vertices would be independent and send at most two edges in total to each matched pair, or the matching augments. Their degree sum would be at most $n$. Give each matched pair opposite signs with independent orientations, and any remaining vertex an independent sign. Then $beta<=m/2-(n-1)/4$, so
$ x<= z/2-(n-1)/4 <= 45n/128. $
For the last inequality, maximize $7d-d^2/n^2$ at $d=33n/4$ in (C).

Otherwise fix a degree $a<=n/2$. Keeping its term in the sum of squared deviations from $2m/n$ gives $n^2 S>=4m^2 n+(2m-n a)^2$. Here $2m-n a>=(3n^2-d)/8>=n^2/4$. It follows that
$ z<= (m d)/(3n^2) - (4(2m-n a)^2)/(3n^3) <= 215n/192. $
Now $x<=z/2-m/(2n)<=131n/384+33/128<=45n/128$.

In both cases $(x-2)^2<=(45n/128-2)^2$. Also $2z-d/8<=d/6-d^2/(24n^2)$, increasing up to our upper bound on $d$. Substitution in (C) gives
$ 0<=11n/8- (33/4)^2/24 + (45n/128-2)^2 -n^2/8-3 < 0. $
The quadratic, linear and constant coefficients are all negative.

*Small orders.* For $2<=n<=27$ loop over $0<=h<=floor((4n^2+n)/64)$. Use
$ r_0=max(0,ceil((4m^2-n^2 m)/(3n^2))), quad X=floor(((n-1)m)/(2n))-2r_0. $
We have $r>=r_0$ and $1<=x<=X$. Discard $X<1$. For $n<=5$ nothing survives. For $n=6,...,27$ the maxima of $2(m-4r_0)+max(1,(X-2)^2)-2h-n-3$ are
#align(center)[
#set text(size:10pt)
#table(columns:(auto,)+(1fr,)*11,align:center,stroke:none,inset:(x:2pt,y:3pt),
  fill:(_,y)=>if calc.even(y) {rgb("e7f0f2")},
[$n$], [6], [7], [8], [9], [10], [11], [12], [13], [14], [15], [16],
[Max.], [$-2$], [$-3$], [$-2$], [$-7$], [$-6$], [$-11$], [$-10$], [$-11$], [$-14$], [$-12$], [$-15$],
[$n$], [17], [18], [19], [20], [21], [22], [23], [24], [25], [26], [27],
[Max.], [$-11$], [$-23$], [$-28$], [$-15$], [$-31$], [$-34$], [$-19$], [$-26$], [$-31$], [$-23$], [$-43$],
)
]
Each entry is an upper bound on the difference of the right and left sides of the last inequality in (C). This contradicts (C) since $2h+n=(n^2+d)/8$. The supplement includes the loop and an independent Lean proof covering all orders. #qed

#pagebreak()
= 9. Sampling neighbours at two adjacent sizes
Theorem A admits a finite refinement. Let $n>=3$ and suppose $1/3<=c<=1$ is such that $3c T<=n rho$. For example $c=1/3$ always works. The complete graph packing bound of Győri and Tuza #refno(9) permits
$ c=(n rho(K_n))/(3binom(n,3)). $
Indeed randomly permute an optimal packing of the complete graph. The expected number of its triangles retained in $F$ is $T rho(K_n)/binom(n,3)$. The label-sum argument and the edge count bound place this value of $c$ in the indicated interval.

*Proposition C.* Put $f_c(0)=0$, $f_c(1)=1$. For $d>=2$ choose the integer $1<=j<=d-1$ with
$ j(j-1)<= c d(d-1)<=j(j+1), quad f_c(d)=(j+1)/2 + (c d(d-1))/(2j). $
Either choice at a tie gives the same value. Then $beta<=2rho$ whenever
#eq("D", $ sum_v d(v) f_c(d(v)) >= n m. $)
For $c=1/3$ it suffices that
$ S/sqrt(3)+m/3 >= n m, quad "in particular if" quad m>=sqrt(3)/4 n(n-1/3). $

#proof At a root of degree $d>=2$, choose uniformly a subset of its neighbours of random size $J in {j,j+1}$, with probabilities giving $bold(E)[J(J-1)]=c d(d-1)$. The interpolation gives $bold(E)J=f_c(d)$. Each pair is selected with probability $c$. At lower degrees select all neighbours.

In the linear term, for $d>=1$ a neighbour $u$ contributes $d(u) f_c(d)/d$ in expectation at this root. Summed over roots, each edge $u v$ contributes
$ d(u) f_c(d(v))/d(v) + d(v) f_c(d(u))/d(u). $
This is at least $f_c(d(u))+f_c(d(v))$. To see why, put $a=d(u)$, $b=d(v)$ with $a>=b$. The difference is $(a-b)(f_c(b)/b-f_c(a)/a)$. It suffices to show that $f_c(d)/d$ is nonincreasing in $d>=1$. Among exchangeable selections of $d$ points with pair probability $c$, our choice maximizes marginal probability, since $(J-j)(J-j-1)>=0$ bounds $bold(E)J$ by $f_c(d)$. Restricting any such selection to $d-1$ points preserves the marginal and all remaining pair probabilities. For one point the maximal marginal is one.

Summing, the expected number of crossing edges times $n$ is at least the left side of (D) minus $6c T$. Thus (D) suffices. Finally $f_(1/3)(d)>=d/sqrt(3)+1/6$ for $d>=1$. Check $d=1,2$ directly. For $d>=3$ the arithmetic–geometric mean gives $f_(1/3)(d)>=1/2+sqrt(d(d-1)/3)$ and $d-sqrt(d(d-1))<=3-sqrt(6)<1/sqrt(3)$. Sum over the degrees and use Cauchy–Schwarz. #qed

The same proof gives the split graph application by Lemma 3. Proposition C is a written refinement. The Lean development proves the independent sampling version in Theorem A.

#pagebreak()
#set text(size:11.35pt)
#set par(leading:0.63em,spacing:0.8em)
= 10. A power criterion and a separation
Let $n>=2$ and take _any_ maximum exterior packing. Put $S=sum_(v in K) d_F(v)^2$ and let $T$ count triangles of $F$. The following application strengthens the degree-sum test $4S+3n>=7n m$ in #refno(6). Write $g=(h/108)^(5/6)$.

*Corollary 7.* If $4S+6n(g+1)>7n m$, then $tau<=2nu$.

#proof Summing common-neighbour lower bounds over the edges gives $3T>=S-n m$. Label the clique bijectively modulo $n$. Group triangles of $F$ by the sum of their three labels modulo $n$. Two triangles of the same sum sharing an edge have the same third vertex. Thus an exterior optimum extends by at least $T/n$ triangles. See also #refno(6). Theorem 1 gives
$ tau-2nu <= m/2 - g - 2(S-n m)/(3n) = (7n m-4S)/(6n)-g < 1. $
Both extrema are integers. #qed

A test in the two original parameters follows by $S>=4m^2/n$. It suffices that
#eq(10, $ 16h+8n <= n^2 + 96/7 (g+1). $)
Indeed put $d=16h+8n-n^2=7n^2-16m$. We need $m d<6n^2(g+1)$. This is clear for $d<=0$, and for $d>0$ use $m<7n^2/16$ and (10). The sufficient condition $16h+8n<=n^2$ of #refno(6) is included.

*An infinite family.* For an integer $u>=1$ put $a=4096u^3$, $s=u^2$ and $n=8a$. Partition the clique into eight equal blocks. For each block introduce $binom(a,2)$ hosts adjacent precisely to that block. Add three classes of $s$ hosts each, adjacent to all blocks except the following omitted pairs. The right column specifies perfect matchings between blocks.
#align(center)[
#table(columns:(auto,auto,auto),align:center,stroke:none,inset:(x:16pt,y:3pt),
  fill:(_,y)=>if y==0 {rgb("e7f0f2")},
  [Class],[Omitted],[Block pairs used],
  [1],[1, 2],[34, 56, 78],
  [2],[3, 4],[15, 27, 68],
  [3],[5, 6],[13, 28, 47])
]
Pack each within-block edge at its own host. For the other hosts use offsets $0,...,s-1$ on cyclic labels modulo $a$ in the three indicated block pairs per class. All nine pairs are distinct. This uses every within-block edge and attains the separate upper bound of $3a$ per large host. Every optimum must saturate both bounds. Thus
$ h=4a^2-4a+9a s, quad m=28a^2-9a s, quad S=6a(7a-2s)^2+2a(7a-3s)^2. $
In particular $4S+3n-7n m=-504a^2s+168a s^2+24a<0$. Set
$ r=ceil((S-n m)/(3n))=ceil(7a^2-15a s/2+7s^2/4). $
This many additional triangles exist. Before rounding, the gap $m/2-2(S-n m)/(3n)$ equals $21a s/2-7s^2/2$, less than $g$ since $h>=4a^2$ and $256/27^(5/6)>21/2$. Even (10) holds since $16h+8n-n^2=144a s$. Yet $m/2-2r>=9a s$ and $x>=7a s$ since $a>=4096s$. As $b>=-2h-4$ and $h<5a^2$, (9) and the earlier test $x=0$ or $b+x(x-1)<0$ both fail. Also $4(h+r)<n(n-3)$. The gap $m/2-2r$ has order $n^(5/3)$.

This separates scalar tests. Theorem A applies too, as $s/a<=1/4096$. Even the cut of four blocks against four leaves at most $12a^2<=2r$ internal residual edges, so the older residual cut method already handles these graphs.


#pagebreak()
#set text(size:11.8pt)
#set par(leading:0.7em,spacing:0.96em)
= 11. Verification, scope and attribution
*Formal results.* The accompanying Lean 4 project represents $K$ and $I$ by finite types and neighbourhoods by a function from hosts to finite subsets of $K$. The edge type tags unordered pairs and host–vertex pairs separately. The cover predicate permits surplus entries, but #raw("AuditCore.prune") intersects with the actual edge set without increasing cost. The minimum $tau$ uses only real edges. Packings are finite pairwise edge-disjoint sets of actual triangles. The formalization works in this neighbourhood model.

In #raw("TuzaSplit.Metrics"), #raw("exterior_iff") and #raw("hostNumber_exterior_spec") identify the matching optimum with the maximum over exterior triangle packings. For Proposition 5 use #raw("Movable.improved_cover") and #raw("Peak.cover_peak") with the same family. The scalar results are #raw("peak_bounds") and #raw("peak_test"). The declarations #raw("budget_five"), #raw("five_for_packing"), #raw("five_for_nu") and #raw("four_fails") give Theorem 2 and the four-vertex example. Lean proves Theorem 2 separately via (8) and a saving for at most five requests.

*Unconditional density statements.* Under #raw("TuzaSplit.RootThree"), #raw("cut_family") proves (A) with parameter $2p$ by rounding a multilinear expression. The statements #raw("bipartize"), #raw("split_score") and #raw("split_density") prove the density theorem in the simple graph model and its residual consequences in the split model. The declaration #raw("ResidualCount.density_quarter") proves (B) independently. The Lean argument derives intermediate bounds before handling the last range. It requires no enumeration certificate from the Python tests.

*Conditional power statement.* The declaration #raw("Power.from_deterministic") takes one proposition #raw("Power.Deterministic K"). It asks for sets $A$ and groups of size at least two with $|A|<=p$, the pair exposure property outside their union and the inequality (M) for every matching. The canonical decomposition and the assembly of those witnesses are justified in Section 3. Some Hall calculations are formalized separately. The full witness construction remains outside Lean.

Given this input, Lean proves the sign bound, the transfer and protection arguments, the second cover and the integer form of (1), namely
$ Y=q+3h-2tau>=0, quad 64h^5<=108^5Y^6. $
The declarations #raw("Density.degree_graph") and #raw("Density.density_graph") use this integral statement for Corollary 7 and (10). The finite sampling refinement of Section 9 and the construction of Section 10 are written arguments.

*Relation to other estimates.* For sufficiently large orders Blumenthal et al. #refno(10) give $2m-3rho<=n^2/2+1$. Thus $m>=2n^2/5+4/5$ gives $rho>=m/4$ and $beta<=m/2<=2rho$. Our all-order estimates have a different scope. Section 10 compares explicit tests on numerical inputs. It does not establish priority or exhibit a graph inaccessible to previous methods. See #refno(3) and #refno(11) for overlapping results with a large clique part.

*AI disclosure.* OpenAI Codex contributed substantially to the mathematical arguments, Lean formalization, testing and writing. DeepSeek and local Qwen models proposed arguments and checks. Gemini reviewed selected mathematical passages. The supplement details the scope of these contributions.

#pagebreak()
= 12. Comparing the numerical thresholds
For a fixed clique size, the entries are the greatest integer $h$ certified by the two-parameter density tests alone. The last column uses the simplified condition of Proposition C at $c=1/3$. It has a written proof. The middle two columns have unconditional Lean proofs.

#align(center)[
#table(columns:(auto,auto,auto,auto,auto),align:right,stroke:none,inset:(x:13pt,y:3pt),
fill:(_,y)=>if y==0 {rgb("e7f0f2")},
[$n$],[Note #refno(6)],[Theorem A],[Theorem B],[Prop. C],
[32],[48],[52],[64],[57],
[64],[224],[242],[257],[251],
[90],[461],[497],[507],[510],
[128],[960],[1033],[1026],[1051],
[256],[3968],[4262],[4100],[4299],
[512],[16128],[17304],[16392],[17378],
[1152],[82368],[88323],[82962],[88489])
]

Any value $0<=h<=q$ can occur. For example, choose $h$ distinct bases and give each a separate host adjacent to just its endpoints. The table compares the numerical conditions, irrespective of other proofs available for the same graphs. In particular, a larger cutoff gives no lower bound on the number of previously untreated graphs.

The residual formulation and the first cover come from #refno(3). We use the arbitrary-cut version in Appendix B.4. For related finite formalizations and a König reduction see #refno(7). The supplement preserves attribution and upstream licences. The preprints, online notes and development records below have different review status. This article makes no claim of first discovery.

#tag("References")
#set text(size:10.6pt)
#set par(hanging-indent:1.42em,leading:0.57em,spacing:0.65em)
\[1\] Z. Tuza. #link("https://doi.org/10.1007/BF01787705")[_A conjecture on triangles of graphs._] Graphs and Combinatorics *6* (1990), 373–380.

\[2\] M. Bonamy, Ł. Bożyk, A. Grzesik, M. Hatzel, T. Masařík, J. Novotná and K. Okrasa. _Tuza's conjecture for threshold graphs._ #link("https://arxiv.org/abs/2105.09871")[arXiv:2105.09871], v3 (2022).

\[3\] J. P. Traverso Gianini. #link("https://github.com/jtraverso/tuza-norin-sun-palomar/blob/ff6cb41ea764a0e308badfa88495d7c4a1aa6f5c/manuscript/tuza-split-draft.md")[_Tuza's conjecture for split graphs with a sufficiently large clique part._] Research draft v0.4 (2026), Lemma 4 and Appendices B.1, B.4. Revision #raw("ff6cb41ea764").

\[4\] Z. Zeng. #link("https://www.preprints.org/manuscript/202608.1304")[_Tuza's Conjecture for Split Graphs with an Eight-Vertex Clique Part and Two Neighborhood Types._] Preprints.org 202608.1304 (2026), Lemma 1.

\[5\] L. Lovász and M. D. Plummer. _Matching Theory._ North-Holland (1986), #link("https://www.kth.se/social/files/568a45dbf2765427a45255e2/GallaiEdmonds.pdf")[Theorem 3.2.1]. See also #link("https://www.sfu.ca/~mdevos/notes/misc/gallai-edmonds.pdf")[_The Gallai–Edmonds Decomposition_], Theorem 2.

\[6\] Casibus Perplexis. #link("https://github.com/Ovidio1988/Erdos-167-Tuza/blob/44b710c944b04a76dced10cbf7e87af0311cdb5a/DENSE.md")[_A sufficient condition for Tuza's inequality from the density of the residual graph._] AI-assisted working note, 16 December 2026. Revision #raw("44b710c944b0").

\[7\] A. Uyar. #link("https://aliuyar.dev/math/tuza-conjecture-split-graphs/")[_Tuza's Conjecture for All K₉-Free Split Graphs, Exact König Kernelization, and All-Order Degree-Three Split Graphs in Lean 4._] Research note (2026).


\[8\] B. Sudakov. #link("https://arxiv.org/pdf/0706.4101#page=3")[_Making a $K_4$-free graph bipartite._] arXiv:0706.4101 (2007), Lemma 2.3.

\[9\] E. Győri and Z. Tuza. #link("https://real-j.mtak.hu/5464/1/StudScientMath_22.pdf#page=326")[_Decompositions of graphs into complete subgraphs of given order._] Studia Scientiarum Mathematicarum Hungarica *22* (1987), 315–320. See Theorem 3 and Proposition 4.

\[10\] A. Blumenthal, B. Lidický, Y. Pehova, F. Pfender, O. Pikhurko and J. Volec. #link("https://doi.org/10.1017/S0963548320000358")[_Sharp bounds for decomposing graphs into edges and triangles._] Combinatorics, Probability and Computing *30* (2021), 271–287. #link("https://arxiv.org/pdf/1909.11371#page=4")[Preprint, Theorem 5].

\[11\] J. P. Traverso Gianini. #link("https://github.com/jtraverso/tuza-norin-sun-palomar/blob/main/ongoing-investigation/tuza-1153/README.md")[_Tuza 1153._] Public development record, consulted 17 December 2026. Its numerical claims are not used in the proofs here.
