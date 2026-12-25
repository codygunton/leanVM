module

public import ProverAsm.Bus.X64.Products.BL.Inline

/-!
# `gkr::prove_products_with`: `BL`'s `next_level` published on the pool (directive 748 on)

- `XP`: at the pool path's cuts, the dispatch's facts (`XD`) and the pool (ghost 69) `PoolAt`'s;
- `pool_fresh`: the pool's region (25, ghost 69) at a dispatch's cut is new at the edge (`Fresh2`):
  data memory, not wrapping, apart from the base regions and `IN_TASK`'s byte, no outer memory;
- `c704_c748`: the branch to the pool, ghost 69 read off `POOL`'s word.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **On the pool's path** (`c748` on): the dispatch's facts (`XD`), the pool (ghost 69) `pool`, and two
threads. -/
def XP (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat) (a : ProductsArgs)
    (t : Fin 3) (pool : BitVec 64) : RtState → (Nat → BitVec 64) → MachineData → Prop :=
  fun σ g d => XD σ0 m0 T lines a t σ g d ∧ g 69 = pool ∧ 2 ≤ T

/-- **Each started worker's parker word does not wrap around and is apart from the `Pool` and the
workers' array**, with two threads (`d` the entry's memory; `PoolPre.parker`). `ProductsPre` does not give it, nor
`hpw` (`Apart pool poolBytes wp (workerBytes * T)`, `PoolPre.workers`): by user decision 12 the
lemmas take both as named hypotheses `hpw` and `hpk`, until `PoolReady` states the array and the
threads' blocks live. -/
def ParkerApart [Kraken.Labels] (p wp : BitVec 64) (T : Nat) (d : DataMem) : Prop :=
  2 ≤ T → ∀ i < T, WordAt d (ProverAsm.Runtime.onceAddr wp i) 4 0 →
    NoWrap (ProverAsm.Runtime.parkerOf d wp i) 4 ∧
    ∀ j < 4, ¬InRange p poolBytes (ProverAsm.Runtime.parkerOf d wp i + BitVec.ofNat 64 j) ∧
      ¬InRange wp (workerBytes * T) (ProverAsm.Runtime.parkerOf d wp i + BitVec.ofNat 64 j)

/-- **A started worker's parker word** at the entry is neither a `Pool` byte nor the array's (`hpk`). -/
theorem ParkerApart.parker [Kraken.Labels] {p wp : BitVec 64} {T : Nat} {d : DataMem} (hpk : ParkerApart p wp T d)
    (hpa : 2 ≤ T → PoolAt p wp T d) {x : BitVec 64} (h : ParkerW T d x) :
    ¬InRange p poolBytes x ∧ ¬InRange wp (workerBytes * T) x := by
  obtain ⟨h2, i, hi, hw, hx⟩ := h
  rw [workersOf_eq (hpa h2)] at hw hx
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
  exact (hpk h2 i hi hw).2 j hj

/-- `BL`'s GOT slots are the runtime's. -/
theorem gots_runtime : ∀ l ∈ gots, l ∈ runtimeSyms := by
  intro l hl
  simp only [gots, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [runtimeSyms]

/-- A base region's size is positive. -/
theorem baseRs_pos : ∀ p ∈ baseRs ++ constRs, 0 < p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [baseRs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
    exact consts_pos _ (List.getElem_mem _)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **`hpk` from the precondition**: `PoolReady`'s `PoolPre.parker`. -/
theorem pre_parker (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) : ParkerApart pool wp T m0.dmem :=
  fun h2 => (hpre.2.2.2.1.1.2.1 h2).parker

/-- **`hpw` from the precondition**: `PoolReady`'s `PoolPre.workers`. -/
theorem pre_workers (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) :
    2 ≤ T → Apart pool poolBytes wp (workerBytes * T) :=
  fun h2 => (hpre.2.2.2.1.1.2.1 h2).workers

/-- **A byte of the `Pool` or of the workers' array**, with two threads (`PoolReady`'s bytes that are the pool's
memory, `PoolMem`'s first two parts). -/
abbrev PoolArr (pool wp : BitVec 64) (T : Nat) (x : BitVec 64) : Prop :=
  (2 ≤ T ∧ InRange pool poolBytes x) ∨ (2 ≤ T ∧ InRange wp (workerBytes * T) x)

omit [Host] in
theorem PoolArr.poolMem {T : Nat} {d : DataMem} {x : BitVec 64} (h : PoolArr pool wp T x) :
    PoolMem pool wp T d x :=
  h.elim (fun h => ⟨h.1, .inl h.2⟩) fun h => ⟨h.1, .inr (.inl h.2)⟩

theorem PoolArr.foot {T : Nat} {x : BitVec 64} (h : PoolArr pool wp T x) : PoolFoot T pool wp cell sc x :=
  h.elim .inl fun h => .inr (.inl h)

/-- **A constant's byte is not the pool's memory**: a table's (`RodataBytes`, `rodata_not`), or a
static a dispatch reads (`SharedApart`). -/
theorem const_not_poolMem (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {c : Label × Nat}
    (hc : c ∈ consts) {i : Nat} (hi : i < c.2) : ¬PoolMem pool wp T m0.dmem (addrOf c.1 + BitVec.ofNat 64 i) := by
  have hsa := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro hm
  simp only [consts, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨t, ht, rfl⟩ | rfl | rfl | rfl
  · exact (E.rodata_not hpre ⟨_, List.mem_map_of_mem (List.mem_of_mem_take ht), inRange_add_self hi⟩).2.2.2.1 hm
  · exact hsa.1 _ hm (.inl (inRange_add_self hi))
  · exact hsa.1 _ hm (.inr (.inl (inRange_add_self hi)))
  · exact hsa.1 _ hm (.inr (.inr (.inr (inRange_add_self hi))))

/-- **A base region's byte is not the pool's memory** (`Std.byte`'s cases): the stack's, an
argument's, a GOT slot's (`GotApart`) or a constant's (`SharedApart`). -/
theorem base_not_poolMem (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {x : BitVec 64}
    (h : scratchRet m0 S x ∨ InRegions (a.regions m0) x ∨ (∃ l ∈ gots, InRange (gotAddr l) 8 x) ∨
      (∃ c ∈ consts, InRange (addrOf c.1) c.2 x)) : ¬PoolMem pool wp T m0.dmem x := by
  intro hx
  have hsa := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd : DispatchReads pool wp T cell m0.dmem x := .inl hx
  rcases h with h | ⟨r, hr, hxr⟩ | ⟨l, hl, h⟩ | ⟨c, hc, h⟩
  · exact (hsa.2.2.2 x hd).1 h
  · have hrs : r ∈ a.regions m0 ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
        (TranscriptTier.rcAddr, TranscriptTier.rcSize) :: vtableRegions (dispatchVtables gkrVtables) :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
    exact (hsa.2.2.2 x hd).2.2.2 ⟨r, List.mem_append_right _ (List.mem_append_left _ hrs), hxr⟩
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
    exact (hsa.2.2.2 _ hd).2.2.1 l (gots_runtime l hl) i hi (by unfold InRange; simp)
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
    exact const_not_poolMem hpre hc hi hx

/-- **A base region's byte is not the pool's nor the array's** (`base_not_poolMem`). -/
theorem base_not_foot (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {x : BitVec 64}
    (h : scratchRet m0 S x ∨ InRegions (a.regions m0) x ∨ (∃ l ∈ gots, InRange (gotAddr l) 8 x) ∨
      (∃ c ∈ consts, InRange (addrOf c.1) c.2 x)) : ¬PoolArr pool wp T x :=
  fun hx => base_not_poolMem hpre h hx.poolMem

/-- **The pool's and the array's bytes are no outer memory**: none of the runtime's, off the stack,
in no block the call may free nor entry line (`SharedApart`, `heap_not_pool`), no parker word
(`hpk`). -/
theorem foot_not_out (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S)
    (hpk : ParkerApart pool wp T m0.dmem) {x : BitVec 64} (hx : PoolArr pool wp T x) : ¬Out σ0 S m0 T sc a x := by
  have hs := pre_stack hpre
  obtain ⟨hst, hown, -, hrs⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 x (.inl hx.poolMem)
  rintro (h | h | h | h | h)
  · exact hown h
  · rw [below_iff hs hS] at h
    exact hst ((scratchRet_iff hs).mpr ⟨h.1, by omega⟩)
  · exact R.heap_not_pool hpre (.inr h) hx.foot
  · obtain ⟨r, hr, hxr⟩ := blocks_regions h
    exact hrs ⟨r, List.mem_append_left _ hr, hxr⟩
  · have := hpk.parker (pre_poolAt hpre) h
    exact hx.elim (fun h => this.1 h.2) fun h => this.2 h.2

/-- **A dispatch's cut's last region** `B` (region `r`, its bytes `P`'s), new at the edge from `A`
(`Fresh2`): data memory now (`hmap`), not wrapping (`hnw`), apart from `B`'s base regions (`A`'s,
`hbase`), `IN_TASK`'s byte (`htk`) and the regions from 25 (`hmid`); no outer memory if not born
(`hout`), outer memory or not data memory then if born (`hborn`). -/
theorem last_fresh (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {P : BitVec 64 → Prop}
    (hbase : ∀ x, (scratchRet m0 S x ∨ InRegions (a.regions m0) x ∨ (∃ l ∈ gots, InRange (gotAddr l) 8 x) ∨
      (∃ c ∈ consts, InRange (addrOf c.1) c.2 x)) → ¬P x) (htk : ¬P (sc.tbs 0 + addrOf inTaskDtpoffLabel))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} (hAs : Std A) (hBs : Std B)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    (hgg : ∀ j, BaseG j → g' j = g j) (htask : (B.regions g')[24]? = some (g' taskG, 1))
    (hgt : g' taskG = sc.tbs 0 + addrOf inTaskDtpoffLabel) {r : Nat} (hlen : B.rs.length = r + 1) {b : BitVec 64}
    {n : Nat} (hp : (B.regions g')[r]? = some (b, n)) (hn : 0 < n) {d : MachineData}
    (hmap : Mapped d.dmem b n) (hnw : NoWrap b n) (hin : ∀ i < n, P (b + BitVec.ofNat 64 i))
    (hmid : ∀ r2 b2 n2, 25 ≤ r2 → r2 < r → (B.regions g')[r2]? = some (b2, n2) → Apart b n b2 n2)
    (hout : r ∉ B.born → ∀ i < n, ¬Out σ0 S m0 T sc a (b + BitVec.ofNat 64 i))
    (hborn : r ∈ B.born → ∀ i < n, Out σ0 S m0 T sc a (b + BitVec.ofNat 64 i) ∨
      m0.dmem.get? (b + BitVec.ofNat 64 i) = none) :
    Fresh2 m0 d (Out σ0 S m0 T sc a) B g' r := by
  intro r' hr' b' n' hb
  obtain rfl : r = r' := by have := R.regions_lt hb; omega
  rw [hp] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 _ => ?_, hout, hborn⟩
  have hr2 : r2 < r := by have := R.regions_lt hb2; omega
  rcases Nat.lt_or_ge r2 24 with h24 | h24
  · have e : (A.envAt k g st.data).regions[r2]? = some (b2, n2) := (Std.region_eq hAs hBs hgg h24).symm.trans hb2
    obtain ⟨p, hpm, hpe⟩ := Option.map_eq_some_iff.mp ((hBs.region g' h24).symm.trans hb2)
    have hn2 : 0 < n2 := by
      have e2 := congrArg Prod.snd hpe
      simp only at e2
      rw [← e2]
      exact baseRs_pos p (List.mem_of_getElem? hpm)
    exact LayoutTables.apart_of_sep (Q := P) hn hn2 hin fun i hi hx =>
      hbase _ (Std.byte hpre hS hAs hA h24 e hi) hx
  rcases Nat.lt_or_ge r2 25 with h25 | h25
  · obtain rfl : r2 = 24 := by omega
    rw [htask] at hb2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
    refine LayoutTables.apart_of_sep (Q := P) hn Nat.one_pos hin fun i hi hx => ?_
    obtain rfl : i = 0 := by omega
    rw [hgt, BitVec.add_zero] at hx
    exact htk hx
  · exact hmid r2 b2 n2 h25 hr2 hb2

/-- **A region of the pool's bytes at a dispatch's cut** `B` (region `r ≥ 25`, the last, not born),
new at the edge from `A` (`last_fresh`: `base_not_foot`, `task_off`, `foot_not_out`). -/
theorem foot_fresh (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    (hpk : ParkerApart pool wp T m0.dmem)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} (hAs : Std A) (hBs : Std B)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    (hgg : ∀ j, BaseG j → g' j = g j) (htask : (B.regions g')[24]? = some (g' taskG, 1))
    (hgt : g' taskG = sc.tbs 0 + addrOf inTaskDtpoffLabel) {r : Nat} (hlen : B.rs.length = r + 1) {b : BitVec 64}
    {n : Nat} (hp : (B.regions g')[r]? = some (b, n)) (hn : 0 < n) (hrb : r ∉ B.born) {d : MachineData}
    (hmap : Mapped d.dmem b n) (hnw : NoWrap b n) (hin : ∀ i < n, PoolArr pool wp T (b + BitVec.ofNat 64 i))
    (hmid : ∀ r2 b2 n2, 25 ≤ r2 → r2 < r → (B.regions g')[r2]? = some (b2, n2) → Apart b n b2 n2) :
    Fresh2 m0 d (Out σ0 S m0 T sc a) B g' r :=
  last_fresh hpre hS (fun x hx => base_not_foot hpre hx) (fun hx => (task_off hpre).2.2.2.2.1 hx.foot) hAs hBs hA
    hgg htask hgt hlen hp hn hmap hnw hin hmid (fun _ i hi => foot_not_out hpre (by omega) hpk (hin i hi))
    fun h => absurd h hrb

/-- **The pool's region at a dispatch's cut** `B` (region 25, `pool`, not born; 26 regions), new at
the edge from `A` (`foot_fresh`). -/
theorem pool_fresh (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S) (h2 : 2 ≤ T)
    (hpk : ParkerApart pool wp T m0.dmem)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} (hAs : Std A) (hBs : Std B)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    (hgg : ∀ j, BaseG j → g' j = g j) (htask : (B.regions g')[24]? = some (g' taskG, 1))
    (hgt : g' taskG = sc.tbs 0 + addrOf inTaskDtpoffLabel) (hlen : B.rs.length = 26)
    (hp : (B.regions g')[25]? = some (pool, poolBytes)) (h25 : 25 ∉ B.born) {d : MachineData}
    (hmap : Mapped d.dmem pool poolBytes) : Fresh2 m0 d (Out σ0 S m0 T sc a) B g' 25 :=
  foot_fresh hpre hS hpk hAs hBs hA hgg htask hgt hlen hp (by decide) h25 hmap
    (pre_poolAt hpre h2).2.2.2.1 (fun _ hi => .inl ⟨h2, inRange_add_self hi⟩) fun _ _ _ h1 h2 => absurd h2 (by omega)

omit [Host] in
/-- A condition among a leaf's holds. -/
theorem cond_of_mem [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} {c : SBool × Bool}
    (h : cs.contains c = true) (hc : CondsOk env cs) : c.1.eval env = c.2 := by
  induction cs with
  | nil => cases h
  | cons c' cs ih =>
    rcases List.mem_cons.mp (List.contains_iff_mem.mp h) with rfl | hm
    · exact hc.1
    · exact ih (List.contains_iff_mem.mpr hm) hc.2

omit [Host] in
/-- `TOPOLOGY`'s counts at a cut whose region 21 it is: the threads' test `thrC` holds only with two threads. -/
theorem thrC_two [Kraken.Labels] {env : Env} (h21 : env.base 21 = addrOf topologyLabel) {T : Nat}
    (ht : TopologyAt T env.mem0) (h : thrC.eval env = true) : 2 ≤ T := by
  obtain ⟨perf, eff, hp, he, -, hT, -⟩ := ht
  have hl : ∀ {o v : Nat}, WordAt env.mem0 (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v →
      env.load 21 o 8 = BitVec.ofNat 64 v := fun {o v} hw => by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h21, hw.2]
  have hx : (Sym.bin .add .W64 (.load 21 8 8) (.load 21 0 8)).eval env = BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
    show BinOp.apply .add .W64 (env.load 21 8 8) (env.load 21 0 8) = _
    rw [hl he, hl (o := 0) (by rw [BitVec.add_zero]; exact hp), ProverX64V3Clmul.Trace.add_ofNat_apply]
    apply BitVec.eq_of_toNat_eq
    simp
  have h' : (!CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (.load 21 8 8) (.load 21 0 8)).eval env)
      (BitVec.ofNat 64 2)) = true := h
  rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide)] at h'
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h'
  have := Nat.mod_le (eff + perf) (2 ^ 64)
  omega

/-- **`c704 → c748`**, the branch to the pool: ghost 69 `POOL`'s word, the pool (`PoolAt`, with two
threads by the leaf's test `thrC`); the
pool's region new (`pool_fresh`); `IN_TASK`'s byte set (off the heap, `task_off`); `XP`. -/
theorem c704_c748 (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    (hpk : ParkerApart pool wp T m0.dmem)
    (t : Fin 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c704 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell sc a t.val (XD σ0 m0 T sc.lines a t) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c704 t.val).i (c704 t.val).S).getD [])
    (hstop : l.stop = .at 748) {st' : MachineState} (hm : Match ((c704 t.val).envAt k g st.data) l.S st'.data)
    (hc : CondsOk ((c704 t.val).envAt k g st.data) l.conds)
    (hpc : st'.pc = Host.addrOf (k + (c748 t.val).i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c748 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell sc a t.val (XP σ0 m0 T sc.lines a t pool) g d)
      (gOf (σOf [] (c704 t.val) (c748 t.val) l.S) ((c704 t.val).envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hpb := hA.p.2
  have hAs : Std (c704 t.val) := cB_std
  have hBs : Std (c748 t.val) := cB_std
  let env := (c704 t.val).envAt k g st.data
  have h704 := ok704 t.val t.isLt
  rw [Bool.and_eq_true] at h704
  have hok' := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h704.1 l hl)).2
  rw [hstop] at hok'
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok'
  obtain ⟨⟨hσ, hok⟩, hthr⟩ := hok'
  rw [hσ]
  have hkeys : KeepsBase [(69, .load 22 0 8)] = true := by decide
  have hout : ∀ j, j ≠ 69 → gOf [(69, .load 22 0 8)] env j = g j := fun j hj =>
    gOf_out (fun q hq => by rw [List.mem_singleton.mp hq]; exact Ne.symm hj) env
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  /- the pool, `POOL`'s word (region 22) -/
  obtain ⟨σ, hB, hxd⟩ := hpb.rt
  obtain ⟨⟨L, hpr, -⟩, -⟩ := hB.pool
  have h2 : 2 ≤ T := thrC_two (env := env) (hAs.const_base rfl hA.m 11 (by rw [consts_length]; decide)) hpr.1.1
    (cond_of_mem hthr hc)
  have hpa := (hpr.1.2.1 h2).pool
  have h22 : env.base 22 = addrOf poolLabel := hAs.const_base rfl hA.m 12 (by rw [consts_length]; decide)
  have h69 : gOf [(69, .load 22 0 8)] env 69 = pool := by
    show env.load 22 0 8 = pool
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h22, BitVec.add_zero]
    show BitVec.ofNat 64 (wordOf st.data.dmem (addrOf poolLabel) 8) = pool
    rw [hpa.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  /- the leaf writes `IN_TASK`'s byte -/
  have hR : ∀ x, InLim env [(24, 0, 1)] x → scratchRet m0 S x ∨ OffHeap σ0 m0 T pool wp cell sc a x := by
    intro x hx
    obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := hx
    obtain rfl := List.mem_singleton.mp hq
    change ((c704 t.val).regions g)[24]? = some (b, sz) at hrb
    have e24 : ((c704 t.val).regions g)[24]? = some (g taskG, 1) := R.cut3_task g
    rw [e24] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    obtain rfl : x = g taskG := BitVec.eq_of_toNat_eq (by simp only at h1 h2; omega)
    rw [hpb.task]
    exact .inr (task_off hpre)
  have hb' : Base m0 (gOf [(69, .load 22 0 8)] env) st'.data :=
    Base.next (fun j hj => gOf_base hkeys hj) hb (hm.df.trans hb.df)
  have hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (420 ≤ j ∧ j < 427) ∨ (111 ≤ j ∧ j < 120)) →
      gOf [(69, .load 22 0 8)] env j = g j := fun j hj => hout j (by
    rcases hj with rfl | rfl | ⟨t', rfl⟩ | hj | hj <;> first | decide | (fin_cases t' <;> decide) | omega)
  have hdirty : (24, 0, 1) ∈ (c748 t.val).dirty := by simp [c748, dispC, cB, cut3, cut2]
  refine pstep hpre hS hAs hBs hA hm hpc hok hkeys (fun q hq => ?_)
    (pool_fresh hpre hS h2 hpk hAs hBs hA (fun j hj => gOf_base hkeys hj) (R.cut3_task _)
      (by rw [hout taskG (by decide)]; exact hpb.task) rfl
      (by rw [R.regions_some (rfl : (c748 t.val).rs[25]? = some (69, 640)), h69]; rfl)
      (by simp [c748, dispC, cB, cut3, cut2]) fun i hi => hk _ (hpa.2.2.1 i hi))
    (fun q hq => ?_) (fun q hq => ?_)
    (hpb.frameT hpre hb' hg hso hk hR fun σ' hB' hxd' =>
      ⟨⟨hxd'.xn.frameT hpre hB' (fun j hj => hout j (by
          rcases hj with h | h | h | h | h | h | h | ⟨t', rfl⟩ | h <;> first | omega | (fin_cases t' <;> decide)))
          hso hk hR, by rw [hout 62 (by decide)]; exact hxd'.big,
          by rw [hout 85 (by decide), hout 62 (by decide), hout 84 (by decide)]; exact hxd'.len⟩, h69, h2⟩)
  · obtain rfl : q = (24, 0, 1) := by
      rw [show (c704 t.val).dirty.tail ++ [(24, 0, 1)] = [(24, 0, 1), (24, 0, 1)] from rfl] at hq
      rcases List.mem_cons.mp hq with h | h
      · exact h
      · exact List.mem_singleton.mp h
    exact .inr fun x h => .inl (R.task_dirty (R.cut3_task g) (R.cut3_task _) hdirty (hout taskG (by decide)) h)
  · have e : (c748 t.val).aliases.tail = [(.var 69, 25, 0)] := rfl
    rw [e, List.mem_singleton] at hq
    subst hq
    show gOf [(69, .load 22 0 8)] env 69 = _
    rw [Env.base_eq (R.regions_some (rfl : (c748 t.val).rs[25]? = some (69, 640)))]
    exact (BitVec.add_zero _).symm
  · exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [c748, dispC, cB, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)

end

end

end ProverAsm.Bus.X64.Products.BL
