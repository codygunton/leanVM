module

public import ProverAsm.Bus.X64.Products.BL.Pool

/-!
# `gkr::prove_products_with`: `BL`'s `next_level` published on the pool (directives 748 to 782)

From `c748` the pool is between a publication and the join (`PoolPub`: `PoolMid` at the
publication's offsets `PubOff`, the workers' array as at the entry). `ParkerApart` (`hpk`) and the
`Pool` apart from the workers' array (`hpw`) are hypotheses by user decision 12.

- `pool_free`: a `Pool` byte is off the heap but for the pool's (`HeapFree`);
- `pool_edge`: a leaf from a dispatch's cut to the next whose writes are the stack's and the
  `Pool`'s at offsets `X` (`PoolW`), the facts after it given;
- `XP.frameF`: the cut's facts across writes to the stack and off the heap but for the pool's;
- `stop1045`, `stop1052`: the publication's slow paths refuted (the dispatch lock free, no thread
  panicking);
- `c748_c782`: the publication (`PoolMid.of_now`, `PoolMid.write`), to `drain` (to the wake loop:
  `Wake.lean`).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverX64V3Clmul.Runtime (PubOff onceAddr parkerOf wAddr)
open ProverX64V3Clmul.Trace (add_ofNat_apply mul_apply shl_apply eq_apply)

set_option Elab.async false

@[expose] public section

/-- **The pool between a publication and the join** with the workers' array as at the entry:
`PoolMid` at the offsets `X` written since. -/
abbrev PoolPub [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (X : Nat → Prop) (σ : RtState) (d : DataMem) : Prop :=
  PoolMid X σ0 m0 σ T pool wp cell sc (freedB a) d ∧ ArrKept m0 wp T d

/-- The ghosts `XP` reads: `XN`'s, the level's length (62), `next`'s (85) and the pool (69). -/
def XPG (j : Nat) : Prop :=
  j = 44 ∨ j = 58 ∨ j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 69 ∨ j = 72 ∨ j = 84 ∨ j = 85 ∨ (∃ t, j = E.blkG t) ∨
    (111 ≤ j ∧ j < 120)

/-- The ghosts `PBP` reads. -/
def PBG (j : Nat) : Prop :=
  j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (420 ≤ j ∧ j < 427) ∨ (111 ≤ j ∧ j < 120)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A `Pool` byte is off the heap but for the pool's** (`HeapFree`): `SharedApart` keeps it from
the runtime, its GOT slots, the arguments, the round constants and the entry's lines; it is data
memory (`PoolAt`). -/
theorem pool_free (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRange pool poolBytes x) : HeapFree σ0 m0 T sc a x := by
  have hd := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 x (.inl (.inl hx))
  refine ⟨hd.2.1, fun hu => ?_, fun ⟨r, hr, hxr⟩ => hd.2.2.2 ⟨r, ?_, hxr⟩, fun hb => ?_,
    fun l hl i hi e => hd.2.2.1 l hl i hi (by rw [e]; unfold InRange; simp)⟩
  · have := poolFoot_mapped hpre.2.2.2.1 (q := x) (.inl hx)
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · simp only [List.mem_append, List.mem_cons] at hr ⊢
    tauto
  · obtain ⟨r, hr, hxr⟩ := blocks_regions hb
    exact hd.2.2.2 ⟨r, List.mem_append_left _ hr, hxr⟩

/-- **A started worker's parker word is off the heap but for the pool's** (`HeapFree`,
`parker_shared`): data memory (`PoolAt.parkerMapped`). -/
theorem parker_free (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : ParkerW T m0.dmem x) : HeapFree σ0 m0 T sc a x := by
  have hd := parker_shared hpre hx
  refine ⟨hd.2.1, fun hu => ?_, fun ⟨r, hr, hxr⟩ => hd.2.2.2 ⟨r, ?_, hxr⟩, fun hb => ?_,
    fun l hl i hi e => hd.2.2.1 l hl i hi (by rw [e]; unfold InRange; simp)⟩
  · have := hpre.2.2.2.1.2.1.2.2.2.2.2.2.2.2.2.2.2.1 x (ParkerW.poolMem hpre.2.2.2.1.2.1 hx)
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · simp only [List.mem_append, List.mem_cons] at hr ⊢
    tauto
  · obtain ⟨r, hr, hxr⟩ := blocks_regions hb
    exact hd.2.2.2 ⟨r, List.mem_append_left _ hr, hxr⟩

/-- **`XP` across writes to the stack and off the heap but for the pool's** (`HeapFree`), under
ghosts that keep its (`XPG`). -/
theorem XP.frameF (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Fin 3}
    {Pl : RtState → DataMem → Prop} {σ : RtState} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hB : RtBP rt S σ0 m0 T sc a t.val Pl σ g d) (h : XP σ0 m0 T sc.lines a t pool σ g d)
    (hg : ∀ j, XPG j → g' j = g j) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ x, W x → scratchRet m0 S x ∨ HeapFree σ0 m0 T sc a x) :
    XP σ0 m0 T sc.lines a t pool σ g' d' :=
  ⟨⟨h.1.xn.frameF hpre hB (fun j hj => hg j (by
      unfold XPG; rcases hj with h | h | h | h | h | h | h | h | h <;> tauto)) hs hk hR,
    by rw [hg 62 (by simp [XPG])]; exact h.1.big,
    by rw [hg 85 (by simp [XPG]), hg 62 (by simp [XPG]), hg 84 (by simp [XPG])]; exact h.1.len⟩,
  by rw [hg 69 (by simp [XPG])]; exact h.2⟩

omit [Host] in
/-- The pool's region (25, ghost 69) of a dispatch's cut. -/
theorem pool_region {c : Cut2} (h : c.rs[25]? = some (69, 640)) (g : Nat → BitVec 64) :
    (c.regions g)[25]? = some (g 69, 640) :=
  R.regions_some h

/-- **A write to the pool's region** at offsets below `640` lands in the next cut's dirty ranges,
the pool kept. -/
theorem pool_dirty {A B : Cut2} (hA : A.rs[25]? = some (69, 640)) (hB : B.rs[25]? = some (69, 640))
    (hBd : (25, 0, 640) ∈ B.dirty) {g g' : Nat → BitVec 64} (hg : g' 69 = g 69) {d d' : MachineData}
    {lo hi : Nat} (hhi : hi ≤ 640) {x : BitVec 64} (h : InLim (A.envAt k g d) [(25, lo, hi)] x) :
    InLim (B.envAt k g' d') B.dirty x := by
  obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hq
  change (A.regions g)[25]? = some (b, sz) at hrb
  rw [pool_region hA] at hrb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
  exact ⟨_, hBd, g' 69, 640, pool_region hB g', by rw [hg]; simp only at h1 ⊢; omega,
    by rw [hg]; simp only at h2 ⊢; omega⟩

/-- **A byte of the pool's region** (25, `pool`) of a cut's environment: the `Pool`'s. -/
theorem pool_inRange (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {A : Cut2}
    (hA : A.rs[25]? = some (69, 640)) {g : Nat → BitVec 64} (h69 : g 69 = pool) {d : MachineData}
    {lo hi : Nat} (hhi : hi ≤ 640) {x : BitVec 64} (h : InLim (A.envAt k g d) [(25, lo, hi)] x) :
    InRange pool poolBytes x ∧ lo ≤ (x - pool).toNat ∧ (x - pool).toNat < hi := by
  obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hq
  change (A.regions g)[25]? = some (b, sz) at hrb
  rw [pool_region hA, h69] at hrb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
  have hnw : pool.toNat + 640 ≤ 2 ^ 64 := hpre.2.2.2.1.2.1.2.2.2.1
  simp only at h1 h2
  have e : (x - pool).toNat = x.toNat - pool.toNat := by rw [BitVec.toNat_sub]; omega
  exact ⟨(inRange_iff hnw).mpr ⟨by omega, by show x.toNat < pool.toNat + 640; omega⟩, by omega, by omega⟩

/-- **A leaf from a dispatch's cut `A` to the next, `B`**, `A` with the pool (region 25, ghost 69,
`pool`), its own dirty ranges `IN_TASK`'s byte and the pool's; `B` the same (`hBp`'s first case) or
without the pool, its only own dirty range `IN_TASK`'s byte (the `Pool`'s bytes `Hp`'s, `PoolMem`): the leaf's writes (`lim`) the
stack's or the `Pool`'s at offsets `X`; `Base` and `PBP` carried, the pool's state `Pl'` and the
cut's facts `Y'` after the writes given by `hY` (which gets them as `PoolW`, off the workers' array,
`SameOutside` and `Kept`); `B`'s new regions, aliases and bounds given. -/
theorem pool_edge (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (hpw : Apart pool poolBytes wp (workerBytes * T)) (hpk : ParkerApart pool wp T m0.dmem) {t : Nat}
    {A B : Cut2} (hAs : Std A) (hBs : Std B)
    (hA25 : A.rs[25]? = some (69, 640)) (hAd : A.dirty.tail = [(24, 0, 1), (25, 0, 640)])
    (hBp : B.rs[25]? = some (69, 640) ∧ B.dirty.tail = [(24, 0, 1), (25, 0, 640)] ∨ B.dirty.tail = [(24, 0, 1)])
    (hA24 : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) (hB24 : ∀ g, (B.regions g)[24]? = some (g taskG, 1))
    {X : Nat → Prop} {Pl Pl' : RtState → DataMem → Prop} {Y Y' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T dtpoff sc a t Pl Y g d) g st) (h69 : g 69 = pool)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hkeys : KeepsBase σ = true)
    (hlim : ∀ q ∈ lim, StackLim q = true ∨ (q.1 = 25 ∧ q.2.2 ≤ 640 ∧ ∀ i, q.2.1 ≤ i → i < q.2.2 → X i) ∨
      ∀ x, InLim (A.envAt k g st.data) [q] x → ParkerW T m0.dmem x)
    (hg : ∀ j, (j = 69 ∨ PBG j) → gOf σ (A.envAt k g st.data) j = g j)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hY : ∀ σr, RtBP rt S σ0 m0 T sc a t Pl σr g st.data → Y σr g st.data →
      PoolW X T pool wp cell sc (InLim (A.envAt k g st.data) lim) →
      (∀ q, InLim (A.envAt k g st.data) lim q → ¬InRange wp (workerBytes * T) q) →
      (∀ x, InLim (A.envAt k g st.data) lim x → scratchRet m0 S x ∨ HeapFree σ0 m0 T sc a x) →
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) →
      Kept st.data.dmem st'.data.dmem →
      Pl' σr st'.data.dmem ∧ Y' σr (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T dtpoff sc a t Pl' Y' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hpb := hA.p.2
  let env := A.envAt k g st.data
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  /- a written byte: the stack's, the `Pool`'s at an offset of `X` or a started worker's parker word -/
  have hR : ∀ x, InLim env lim x → scratchRet m0 S x ∨
      (InRange pool poolBytes x ∧ (x - pool).toNat < poolBytes ∧ X (x - pool).toNat) ∨ ParkerW T m0.dmem x := by
    intro x ⟨q, hq, b, sz, hrb, h1, h2⟩
    rcases hlim q hq with hs | ⟨h25, hhi, hX⟩ | hP
    rotate_left 2
    · exact .inr (.inr (hP x ⟨q, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩))
    · exact .inl (E.stackLim_scratch hpre hS hAs hA.fixed hb (lim := [q])
        (fun q' hq' => by rw [List.mem_singleton.mp hq']; exact hs)
        ⟨q, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩)
    · obtain ⟨r, lo, hi⟩ := q
      simp only at h25 hhi hX
      subst h25
      obtain ⟨hin, hlo, hlt⟩ := pool_inRange hpre hA25 h69 hhi (k := k) (d := st.data)
        ⟨(25, lo, hi), List.mem_singleton_self _, b, sz, hrb, h1, h2⟩
      exact .inr (.inl ⟨hin, by unfold poolBytes; omega, hX _ hlo hlt⟩)
  have hpa := hpre.2.2.2.1.2.1
  have hRF : ∀ x, InLim env lim x → scratchRet m0 S x ∨ HeapFree σ0 m0 T sc a x := fun x hx => by
    rcases hR x hx with h | h | h
    · exact .inl h
    · exact .inr (pool_free hpre h.1)
    · exact .inr (parker_free hpre h)
  have hW : PoolW X T pool wp cell sc (InLim env lim) := fun q hq hf => by
    rcases hR q hq with hs | ⟨-, hlt, hX⟩ | hP
    · exact (PoolFoot.not_stack hpre hs hf).elim
    · exact ⟨_, hlt, hX, (ProverX64V3Clmul.Runtime.addr_of_sub' pool q).symm⟩
    · exact ((PoolFoot.of_poolMem hpre (ParkerW.poolMem hpa hP) hf).elim (hpk.parker hpa hP).1
        (hpk.parker hpa hP).2).elim
  have hnarr : ∀ q, InLim env lim q → ¬InRange wp (workerBytes * T) q := fun q hq ha => by
    rcases hR q hq with hs | ⟨hin, -⟩ | hP
    · exact PoolFoot.not_stack hpre hs (.inr (.inl ha))
    · exact pool_not_array hpa hpw hin ha
    · exact (hpk.parker hpa hP).2 ha
  have hb' : Base m0 (gOf σ env) st'.data := Base.next (fun j hj => gOf_base hkeys hj) hb (hm.df.trans hb.df)
  have hBt : (24, 0, 1) ∈ B.dirty := by
    obtain ⟨tB, htB⟩ := hBs.dirty
    have hBd : B.dirty.tail = [(24, 0, 1), (25, 0, 640)] ∨ B.dirty.tail = [(24, 0, 1)] := hBp.imp_left (·.2)
    rw [htB] at hBd ⊢
    rw [List.tail_cons] at hBd
    rcases hBd with hBd | hBd <;> (rw [hBd]; simp)
  have hg69 : gOf σ env 69 = g 69 := hg 69 (.inl rfl)
  /- a write to the pool's region: `B`'s pool's dirty range, or `Hp`'s (`PoolMem`) -/
  have hpw' : ∀ {lo hi : Nat}, hi ≤ 640 → ∀ x, InLim env [(25, lo, hi)] x →
      InLim (B.envAt k (gOf σ env) st'.data) B.dirty x ∨ Hp S σ0 T pool wp sc a m0 g x := fun hhi x h => by
    rcases hBp with ⟨hB25, hBd⟩ | -
    · have hBd' : (25, 0, 640) ∈ B.dirty := by
        obtain ⟨tB, htB⟩ := hBs.dirty
        rw [htB] at hBd ⊢
        rw [List.tail_cons] at hBd
        rw [hBd]
        simp
      exact .inl (pool_dirty hA25 hB25 hBd' hg69 hhi h)
    · exact .inr (.inl (.inr (.inr (.inr (.inl (.inl (pool_inRange hpre hA25 h69 hhi h).1))))))
  refine pstep hpre hS hAs hBs hA hm hpc hok hkeys (fun q hq => ?_) hfr hal hbd
    (hpb.frameF hpre hb' (fun j hj => hg j (.inr hj)) hso hk hRF fun σr hB hy => hY σr hB hy hW hnarr hRF hso hk)
  rcases List.mem_append.mp hq with hq | hq
  · rw [hAd] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inr fun x h => .inl (R.task_dirty (hA24 g) (hB24 _) hBt (hg taskG (.inr (.inr (.inl rfl)))) h)
    · exact .inr fun x h => hpw' le_rfl x h
  · rcases hlim q hq with hs | ⟨h25, hhi, -⟩ | hP
    · exact .inl hs
    · obtain ⟨r, lo, hi⟩ := q
      simp only at h25 hhi
      subst h25
      exact .inr fun x h => hpw' hhi x h
    · exact .inr fun x h => .inr (.inl (.inr (.inr (.inr (.inl (ParkerW.poolMem hpa (hP x h)))))))

/-- **The pool's alias** (`.var 69`, region 25) at a dispatch's cut. -/
theorem alias69 {B : Cut2} (hB25 : B.rs[25]? = some (69, 640)) (g : Nat → BitVec 64) (d : MachineData) :
    (Sym.var 69).eval (B.envAt k g d) = (B.envAt k g d).base 25 + BitVec.ofInt 64 0 := by
  rw [Env.base_eq (pool_region hB25 g)]
  exact (BitVec.add_zero _).symm

/-! ## The publication's refuted slow paths -/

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

/-- **No thread panicking** at a standard cut (`GLOBAL_PANIC_COUNT`, region 23, `NoPanic`): the
slow path's test (`panicC`) is false. -/
theorem panicC_false {A : Cut2} (hAs : Std A) {g : Nat → BitVec 64} {st : MachineState}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {Out : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 Out H A P g st) (hnp : NoPanic st.data.dmem) :
    panicC.eval (A.envAt k g st.data) = false := by
  have h23 : (A.envAt k g st.data).base 23 = addrOf globalPanicCountLabel :=
    hAs.const_base rfl hA.m 13 (by rw [consts_length]; decide)
  have hl : (A.envAt k g st.data).load 23 0 8 = 0#64 := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h23, BitVec.add_zero]
    show BitVec.ofNat 64 (wordOf st.data.dmem (addrOf globalPanicCountLabel) 8) = 0#64
    rw [hnp.2]
  simp only [panicC, SBool.eval, Sym.eval, hl]
  rfl

/-- **A lock's futex word free** (`0`, 4 bytes at `o` of the pool, region 25): the `cmpxchg`'s test
(`lockC`) is true. -/
theorem lockC_true {A : Cut2} (hA25 : A.rs[25]? = some (69, 640)) {g : Nat → BitVec 64} (h69 : g 69 = pool)
    {d : MachineData} {o : Nat} (hw : WordAt d.dmem (pool + BitVec.ofNat 64 o) 4 0) :
    (lockC o).eval (A.envAt k g d) = true := by
  have hl : (A.envAt k g d).load o0 o 4 = 0#64 := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq (pool_region hA25 g), h69]
    show BitVec.ofNat 64 (wordOf d.dmem (pool + BitVec.ofNat 64 o) 4) = 0#64
    rw [hw.2]
  simp only [lockC, SBool.eval, Sym.eval, hl]
  rfl

/-! ## The publication -/

omit [Host] in
/-- **The pool's path's leaves** of tree `t` (`okPool_t`). -/
theorem okPool : ∀ t < 3,
    ((run code jumpTargets stops (c748 t).i (c748 t).S).getD []).all (ok748L t) &&
    ((run code jumpTargets stops (c1013 t).i (c1013 t).S).getD []).all (ok1013L t) &&
    ((run code jumpTargets stops (c1021 t).i (c1021 t).S).getD []).all (ok1021L t) &&
    ((run code jumpTargets stops (c1032 t).i (c1032 t).S).getD []).all (ok1032L t) &&
    ((run code jumpTargets stops (c782 t).i (c782 t).S).getD []).all (ok782L t) &&
    ((run code jumpTargets stops (c787 t).i (c787 t).S).getD []).all (ok787L t) &&
    ((run code jumpTargets stops (c790 t).i (c790 t).S).getD []).all (ok790L t) = true
  | 0, _ => okPool_0
  | 1, _ => okPool_1
  | 2, _ => okPool_2
  | _ + 3, h => absurd h (by omega)

omit [Host] in
/-- The publication's writes: the frame's words (the stack) and the `Pool`'s at `PubOff`. -/
theorem pubLim_ok : ∀ q ∈ pubLim, StackLim q = true ∨
    (q.1 = 25 ∧ q.2.2 ≤ 640 ∧ ∀ i, q.2.1 ≤ i → i < q.2.2 → PubOff i) := by
  intro q hq
  simp only [pubLim, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  all_goals exact .inr ⟨rfl, by decide, fun i h1 h2 => by dsimp only at h1 h2; unfold PubOff; omega⟩

/-- The bounds a dispatch's cut adds: none. -/
theorem dispC_noBounds {c : Cut2} (h : c.bounds.drop 17 = []) {g : Nat → BitVec 64} {d : MachineData} :
    ∀ q ∈ c.bounds.drop 17, (q.1.eval (c.envAt k g d)).toNat < q.2 := fun q hq => by
  rw [h] at hq; cases hq

/-- **The publication** (`c748`'s leaf at `c782`, at most one worker): `Pool::job`, the counter,
`entry`, `exited` and the dispatch lock written (`pubLim`, `PubOff`); the pool between the
publication and the join (`PoolMid.of_now`, `PoolMid.write`), the array kept; `XP`. -/
theorem c748_c782 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (hpw : Apart pool poolBytes wp (workerBytes * T)) (hpk : ParkerApart pool wp T m0.dmem)
    (t : Fin 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c748 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val (XP σ0 m0 T sc.lines a t pool) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c748 t.val).i (c748 t.val).S).getD [])
    (hstop : l.stop = .at 782) {st' : MachineState} (hm : Match ((c748 t.val).envAt k g st.data) l.S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (c782 t.val).i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c782 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T dtpoff sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
        (XP σ0 m0 T sc.lines a t pool) g d)
      (gOf [] ((c748 t.val).envAt k g st.data)) st' := by
  have hall := okPool t.val t.isLt
  simp only [Bool.and_eq_true] at hall
  have h := List.all_eq_true.mp hall.1.1.1.1.1.1 l hl
  simp only [ok748L, Bool.and_eq_true] at h
  have hok := h.1.2
  rw [hstop] at hok
  simp only [bne_self_eq_false, Bool.false_or] at hok
  obtain ⟨σ, -, hxp⟩ := hA.p.2.rt
  refine pool_edge hpre hS hpw hpk cB_std cB_std rfl rfl (.inl ⟨rfl, rfl⟩) (fun g => R.cut3_task g)
    (fun g => R.cut3_task g) (X := PubOff) hA hxp.2 hm hpc hok rfl (fun q hq => (pubLim_ok q hq).imp_right .inl) (fun _ _ => rfl)
    (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => ?_)
    (dispC_noBounds (List.drop_eq_nil_of_le (by simp [cB, cut3, cut2, alignB, constAl, consts_length])))
    fun σr hB hy hW hnarr hRF hso hk => ⟨⟨PoolMid.write hpre hpw (PoolMid.of_now hB.pool.1) hk hso hW,
      fun q hq => (hso q fun hl => hnarr q hl hq).trans (hB.pool.2 q hq)⟩, XP.frameF hpre hB hy (fun _ _ => rfl) hso hk hRF⟩
  change q ∈ [((.var 69 : Sym), 25, (0 : Int))] at hq
  rw [List.mem_singleton] at hq
  subst hq
  exact alias69 rfl _ _

end

end

end ProverAsm.Bus.X64.Products.BL
