module

public import ProverAsm.Bus.X64.Products.BL.Pub

/-!
# `gkr::prove_products_with`: `BL`'s wake loop (directives 748, 1013, 1021, 1032 to 782)

After the publication with more than one worker, the loop visits workers `1` to `T - 1`
(`XWL`: the array (70), the end (71, `24 (T - 1)`), worker `k + 1`'s offset (81, `24 k`)): at its
head (`c1013`) the worker's block (82, `wAt`), parked (`c1021`) its parker word (83, `pAt`), born:
a started worker's (`RecW`, outer memory). The loop writes only the parker words.

- `c748_c1013`: the publication, to worker 1 (`σP`, `twoC`);
- `wake_next`, `wake_end`: from a cut of the loop to the next worker's head (`σW`, `endC` false) or
  to `drain` (`endC` true);
- `c1013_c1021`: a started worker (`σK`, `onceC` false), its parker word new (`last_fresh`);
- `c1021_c1032`: the futex wake (`FutexWakeSpec`).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverX64V3Clmul.Runtime (PubOff wAddr wAddr_inRange wAddr_noWrap wAddr_alias
  and32_self_apply mul24_lt)
open ProverX64V3Clmul.Trace (add_ofNat_apply mul_apply shl_apply eq_apply wordOf_lt')

set_option Elab.async false

@[expose] public section

/-- **In the wake loop**, worker `k + 1`'s turn (`k + 1 < T`): `XP`, the workers' array (70), the
loop's end (71, `24 (T - 1)`), the offset (81, `24 k`) and the cut's own `Q k`. -/
def XWL (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat) (a : ProductsArgs)
    (t : Fin 3) (pool wp : BitVec 64) (Q : Nat → (Nat → BitVec 64) → Prop) :
    RtState → (Nat → BitVec 64) → MachineData → Prop :=
  fun σ g d => XP σ0 m0 T lines a t pool σ g d ∧ g 70 = wp ∧ g 71 = BitVec.ofNat 64 (24 * (T - 1)) ∧
    ∃ k, k + 1 < T ∧ g 81 = BitVec.ofNat 64 (24 * k) ∧ Q k g

/-- At the loop's head (`c1013`): the worker's block (82). -/
def wAt (wp : BitVec 64) (k : Nat) (g : Nat → BitVec 64) : Prop := g 82 = wAddr wp (k + 1)

/-- At a parked, started worker (`c1021`): its parker word (83), started at the entry or later (`RecW`). -/
def pAt [Kraken.Labels] (σ0 : RtState) (T : Nat) (m0 : MachineData) (_ : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ i < 4, RecW σ0 T m0 (g 83 + BitVec.ofNat 64 i)

/-- The ghosts the wake loop's edges set. -/
def WakeK (j : Nat) : Prop := j = 70 ∨ j = 71 ∨ j = 81 ∨ j = 82 ∨ j = 83 ∨ j = 89

theorem wake_keep {j : Nat} (hj : j = 69 ∨ PBG j ∨ XPG j) : ¬WakeK j := by
  have hb : ∀ t : Fin 3, ¬WakeK (E.blkG t) := by unfold WakeK; decide
  unfold PBG XPG at hj
  unfold WakeK
  rcases hj with rfl | (rfl | rfl | ⟨t, rfl⟩ | h | h) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨t, rfl⟩ | h)
  all_goals first | decide | exact hb t | omega

/-- A ghost `XP`, `PBP` or the pool's, which the wake loop's edges keep. -/
theorem gOf_wake [Kraken.Labels] {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, WakeK q.1) (env : Env) {j : Nat}
    (hj : j = 69 ∨ PBG j ∨ XPG j) : gOf σ env j = env.vars j :=
  gOf_out (fun q hq e => wake_keep hj (by rw [← e]; exact hσ q hq)) env

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- The workers' array's `24 T` bytes fit (`NoWrap`). -/
theorem t24 (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) : 24 * T < 2 ^ 64 := by
  rcases Nat.lt_or_ge T 2 with h2 | h2
  · omega
  have := (ProverX64V3Clmul.Runtime.PoolAt.array (pre_poolAt hpre h2)).2
  unfold NoWrap workerBytes at this
  exact mul24_lt (by omega)

omit [Host] in
/-- `24 T` as the walk computes it off the count (`(T << 3) + (T << 3) 2`). -/
theorem cnt24_eval [Kraken.Labels] {env : Env} {x : Sym} (h : x.eval env = BitVec.ofNat 64 T) :
    (Sym.bin .add .W64 (.bin .shl .W64 x (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 x (.lit 3)) (.lit 2))).eval env =
      BitVec.ofNat 64 (24 * T) := by
  simp only [Sym.eval, h, shl_apply _ _ (by decide : 3 < 64), mul_apply, add_ofNat_apply]
  congr 1
  omega

omit [Host] in
/-- A 32-bit equality of two values below `2 ^ 32`. -/
theorem eq32_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, NativeRustcX64.Sym.low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · intro h; rw [h]

omit [Host] in
/-- **The loop's end test** (`endC`): past the last worker. -/
theorem endC_eval [Kraken.Labels] {env : Env} {kk : Nat} (h24 : 24 * T < 2 ^ 64) (hk : kk + 1 < T)
    (h71 : env.vars 71 = BitVec.ofNat 64 (24 * (T - 1))) (h81 : env.vars 81 = BitVec.ofNat 64 (24 * kk)) :
    endC.eval env = decide (kk + 2 = T) := by
  show CmpOp.apply .eq .W64 (env.vars 71) (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (env.vars 81)) = _
  rw [h81, add_ofNat_apply, h71, eq_apply (by omega) (by omega)]
  simp only [decide_eq_decide]
  omega

omit [Host] in
/-- **The next worker** (`σW`): its offset `24 (k + 1)` and block. -/
theorem σW_eval [Kraken.Labels] {env : Env} {kk : Nat} (h70 : env.vars 70 = wp)
    (h81 : env.vars 81 = BitVec.ofNat 64 (24 * kk)) :
    gOf σW env 81 = BitVec.ofNat 64 (24 * (kk + 1)) ∧ gOf σW env 82 = wAddr wp (kk + 2) := by
  have e81 : (Sym.bin .add .W64 (.lit 24) (.var 81)).eval env = BitVec.ofNat 64 (24 * (kk + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (env.vars 81) = _
    rw [h81, add_ofNat_apply]
    congr 1
    omega
  refine ⟨e81, ?_⟩
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.vars 70) ((Sym.bin .add .W64 (.lit 24) (.var 81)).eval env))
    (BitVec.ofNat 64 24) = _
  rw [e81, h70, ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, BitVec.add_assoc, ← BitVec.ofNat_add, wAddr]
  congr 2

/-- **Worker `j`'s block** (region 26, 17 bytes at ghost 82, born: a late worker writes its entry) of a cut `B` of the
loop, new at the edge from `A` (`last_fresh`): the array's bytes, apart from the `Pool` (`hpw`). -/
theorem blk_fresh (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S) (h2 : 2 ≤ T)
    (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} (hAs : Std A) (hBs : Std B)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    (hgg : ∀ j, BaseG j → g' j = g j) (htask : (B.regions g')[24]? = some (g' taskG, 1))
    (hgt : g' taskG = sc.tbs 0 + addrOf inTaskDtpoffLabel) (hlen : B.rs.length = 27) (h25 : B.rs[25]? = some (69, 640))
    (h26 : B.rs[26]? = some (82, 17)) (hb26 : 26 ∈ B.born) (h69 : g' 69 = pool) {j : Nat} (hj0 : 0 < j) (hj : j < T)
    (h82 : g' 82 = wAddr wp j) {d : MachineData} (hk : Kept m0.dmem d.dmem) :
    Fresh2 m0 d (Out σ0 S m0 T sc a) B g' 26 := by
  have hpa := pre_poolAt hpre h2
  have hin : ∀ i < 17, InRange wp (workerBytes * T) (g' 82 + BitVec.ofNat 64 i) := fun i hi => by
    rw [h82]; exact wAddr_inRange hj (by omega)
  have hpool : ∀ x, InRange wp (workerBytes * T) x → PoolMem pool wp T m0.dmem x := fun _ h => ⟨h2, .inr (.inl h)⟩
  refine last_fresh hpre hS (P := InRange wp (workerBytes * T)) (fun x hx h => base_not_poolMem hpre hx (hpool x h))
    (fun h => (task_off hpre).2.2.2.2.1 (.inr (.inl ⟨h2, h⟩))) hAs hBs hA hgg htask hgt hlen (R.regions_some h26)
    (by decide) (fun i hi => hk _ (hpa.2.2.2.2.2.2.2.2.2.2.2.1 _ (hpool _ (hin i hi))))
    (by have := wAddr_noWrap hj (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2; rw [← h82] at this
        unfold NoWrap at this ⊢; omega)
    hin (fun r2 b2 n2 h1 hlt hb2 => ?_) (fun h => absurd hb26 h)
    fun _ i hi => .inl (.inr (.inr (.inr (.inr (.inr ⟨h2, .inr ⟨j, hj0, hj, ?_⟩⟩)))))
  · obtain rfl : r2 = 25 := by omega
    rw [R.regions_some h25, h69] at hb2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
    exact LayoutTables.apart_of_sep (Q := InRange wp (workerBytes * T)) (by decide) (by decide) hin
      fun i hi hx => pool_not_array hpa (hpw h2) (inRange_add_self (show i < poolBytes from hi)) hx
  · rw [workersOf_eq hpa, h82]
    exact inRange_add_self (Nat.lt_trans hi (by decide))

/-- **A worker's block's alias** (`70 + 81`, region 26 less `24`). -/
theorem alias_blk {B : Cut2} (h26 : B.rs[26]? = some (82, 17)) {g : Nat → BitVec 64} {d : MachineData}
    {kk : Nat} (h70 : g 70 = wp) (h81 : g 81 = BitVec.ofNat 64 (24 * kk)) (h82 : g 82 = wAddr wp (kk + 1)) :
    (Sym.bin .add .W64 (.var 70) (.var 81)).eval (B.envAt k g d) =
      (B.envAt k g d).base 26 + BitVec.ofInt 64 (-24) := by
  rw [Env.base_eq (R.regions_some h26)]
  show BinOp.apply .add .W64 (g 70) (g 81) = _
  rw [h70, h81, h82, ProverX64V3Clmul.Trace.add_apply]
  exact wAddr_alias

/-- **A leaf of the wake loop from `A` to `B`** (both dispatch cuts with the pool), the pool between
the publication and the join (`PoolPub` at `PubOff`): its writes the stack's or started workers'
parker words; ghosts `XP`'s, `PBP`'s and the pool's kept; `B`'s new regions, aliases and bounds and
the cut's facts after it (`hY`, from `XP` after the writes) given. -/
theorem pub_edge (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T)) {t : Fin 3}
    {A B : Cut2} (hAs : Std A) (hBs : Std B)
    (hA25 : A.rs[25]? = some (69, 640)) (hB25 : B.rs[25]? = some (69, 640))
    (hAd : A.dirty.tail = [(24, 0, 1), (25, 0, 640)]) (hBd : B.dirty.tail = [(24, 0, 1), (25, 0, 640)])
    (hA24 : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) (hB24 : ∀ g, (B.regions g)[24]? = some (g taskG, 1))
    {Y Y' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    (hYp : ∀ σ g d, Y σ g d → XP σ0 m0 T sc.lines a t pool σ g d)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff) Y g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hkeys : KeepsBase σ = true)
    (hlim : ∀ q ∈ lim, StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x → RecW σ0 T m0 x)
    (hg : ∀ j, (j = 69 ∨ PBG j ∨ XPG j) → gOf σ (A.envAt k g st.data) j = g j)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hY : ∀ σr, Y σr g st.data → XP σ0 m0 T sc.lines a t pool σr (gOf σ (A.envAt k g st.data)) st'.data →
      Y' σr (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff) Y' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨σ', -, hy⟩ := hA.p.2.rt
  exact pool_edge hpre hS (hYp _ _ _ hy).2.2 hAs hBs hA25 hAd (.inl ⟨hB25, hBd⟩) hA24 hB24 (X := PubOff) hA
    (hYp _ _ _ hy).2.1 hm hpc
    hok hkeys (fun q hq => (hlim q hq).elim .inl fun h => .inr (.inr h)) (fun j hj => hg j (hj.imp_right .inl))
    hfr hal hbd fun σr hB hy hW hRF hso hk =>
      ⟨fun hrt => PoolMid.write hpre hpw hB.pool hk hso hW hrt.2.1,
        hY σr hy (XP.frameF hpre hB (hYp _ _ _ hy) (fun j hj => hg j (.inr (.inr hj))) hso hk hRF)⟩

/-! ## The publication to the first worker -/

/-- **The publication to the wake loop** (`c748`'s leaf at `c1013`, more than one worker: `twoC`):
the publication's writes as at `drain` (`c748_c782`), worker 1's turn (`σP`: the array off
`Pool::workers`, the end off the count `T`, the offset `0`), its block new (`blk_fresh`). -/
theorem c748_c1013 (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T))
    (t : Fin 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c748 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell sc a t.val (XP σ0 m0 T sc.lines a t pool) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c748 t.val).i (c748 t.val).S).getD [])
    (hstop : l.stop = .at 1013) {st' : MachineState} (hm : Match ((c748 t.val).envAt k g st.data) l.S st'.data)
    (hc : CondsOk ((c748 t.val).envAt k g st.data) l.conds) (hpc : st'.pc = Host.addrOf (k + (c1013 t.val).i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c1013 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
        (XWL σ0 m0 T sc.lines a t pool wp (wAt wp)) g d)
      (gOf σP ((c748 t.val).envAt k g st.data)) st' := by
  have hall := okPool t.val t.isLt
  simp only [Bool.and_eq_true] at hall
  have h := List.all_eq_true.mp hall.1.1.1.1.1.1 l hl
  simp only [ok748L, Bool.and_eq_true] at h
  have hok := h.2
  rw [hstop] at hok
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hok, hhd⟩ := hok
  let env := (c748 t.val).envAt k g st.data
  obtain ⟨σ, hB, hxp⟩ := hA.p.2.rt
  obtain ⟨L, hpr, -⟩ := hB.pool
  have hpa := (hpr.1.2.1 hxp.2.2).pool
  obtain ⟨-, -, -, -, -, -, hT1⟩ := hpr.1.1
  have h24 := t24 hpre
  /- the `Pool`'s words the edge reads -/
  have hb25 : env.base 25 = pool := by rw [Env.base_eq (pool_region rfl g)]; exact hxp.2.1
  have hld : ∀ o v, WordAt st.data.dmem (pool + BitVec.ofNat 64 o) 8 v → env.load o0 o 8 = BitVec.ofNat 64 v :=
    fun o v hw => by
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, show o0 = 25 from rfl, hb25]
      show BitVec.ofNat 64 (wordOf st.data.dmem _ 8) = _
      rw [hw.2]
  have h576 : env.load o0 576 8 = wp := by
    rw [hld 576 _ (ProverX64V3Clmul.Runtime.PoolAt.workers hpa).1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h584 : env.load o0 584 8 = BitVec.ofNat 64 T := hld 584 _ (ProverX64V3Clmul.Runtime.PoolAt.workers hpa).2
  /- more than one worker -/
  have hT2 : 1 < T := by
    have e : (!CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.bin .shl .W64 (.load o0 584 8) (.lit 3))
        (.bin .mul .W64 (.bin .shl .W64 (.load o0 584 8) (.lit 3)) (.lit 2))).eval env) (BitVec.ofNat 64 24)) = true :=
      condsOk_head hhd hc
    rw [cnt24_eval (x := .load o0 584 8) h584, eq_apply h24 (by decide)] at e
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at e
    omega
  /- worker 1's ghosts -/
  have e70 : gOf σP env 70 = wp := h576
  have e71 : gOf σP env 71 = BitVec.ofNat 64 (24 * (T - 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592)
      ((Sym.bin .add .W64 (.bin .shl .W64 (.load o0 584 8) (.lit 3))
        (.bin .mul .W64 (.bin .shl .W64 (.load o0 584 8) (.lit 3)) (.lit 2))).eval env) = _
    rw [cnt24_eval (x := .load o0 584 8) h584, add_ofNat_apply]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show 18446744073709551592 + 24 * T = 24 * (T - 1) + 2 ^ 64 by omega, Nat.add_mod_right]
  have e81 : gOf σP env 81 = BitVec.ofNat 64 (24 * 0) := rfl
  have e82 : gOf σP env 82 = wAddr wp 1 := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.load o0 576 8) (BitVec.ofNat 64 0)) (BitVec.ofNat 64 24) = _
    rw [h576, ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have hkeys : KeepsBase σP = true := by decide
  have hg : ∀ j, (j = 69 ∨ PBG j ∨ XPG j) → gOf σP env j = g j :=
    fun j hj => gOf_wake (by unfold WakeK; decide) env hj
  have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  refine pool_edge hpre hS hT2 cB_std cB_std rfl rfl (.inl ⟨rfl, rfl⟩) (fun g => R.cut3_task g)
    (fun g => R.cut3_task g)
    (X := PubOff) hA hxp.2.1 hm hpc hok hkeys (fun q hq => (pubLim_ok q hq).imp_right .inl)
    (fun j hj => hg j (hj.imp_right .inl))
    (blk_fresh hpre hS hT2 hpw cB_std cB_std hA (fun j hj => gOf_base hkeys hj) (R.cut3_task _)
      (by rw [hg taskG (.inr (.inl (.inr (.inl rfl))))]; exact hA.p.2.task) rfl rfl rfl (by simp [cB, cut3, cut2])
      (by rw [hg 69 (.inl rfl)]; exact hxp.2.1) Nat.one_pos hT2 e82 hk0)
    (fun q hq => ?_)
    (dispC_noBounds (List.drop_eq_nil_of_le (by simp [cB, cut3, cut2, alignB, constAl, consts_length])))
    fun σr hB hy hW hRF hso hk => ⟨fun hrt => PoolMid.write hpre hpw (PoolMid.of_now hT2 hB.pool) hk hso hW hrt.2.1,
      XP.frameF hpre hB hy (fun j hj => hg j (.inr (.inr hj))) hso hk hRF, e70, e71, 0, hT2, e81, e82⟩
  change q ∈ [((.var 69 : Sym), 25, (0 : Int)), (.bin .add .W64 (.var 70) (.var 81), 26, -24)] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact alias69 rfl _ _
  · exact alias_blk rfl e70 e81 e82

/-! ## The loop -/

/-- **To the next worker's turn** (`σW`, the end test `endC` false) from a cut `A` of the loop
(`c1013`, `c1021`, `c1032`), the leaf's writes `lim` the stack's or parker words: its block new
(`blk_fresh`). -/
theorem wake_next (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T)) {t : Fin 3}
    {A : Cut2} (hAs : Std A) (hA25 : A.rs[25]? = some (69, 640)) (hAd : A.dirty.tail = [(24, 0, 1), (25, 0, 640)])
    (hA24 : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) {Q : Nat → (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
        (XWL σ0 m0 T sc.lines a t pool wp Q) g d) g st)
    {Sy : SState} {cs : List (SBool × Bool)} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hc : CondsOk (A.envAt k g st.data) cs) (hhd : cs.head? = some (endC, false))
    (hpc : st'.pc = Host.addrOf (k + (c1013 t.val).i)) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σW A (c1013 t.val) 26 Sy lim = true)
    (hlim : ∀ q ∈ lim, StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x → RecW σ0 T m0 x) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c1013 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
        (XWL σ0 m0 T sc.lines a t pool wp (wAt wp)) g d)
      (gOf σW (A.envAt k g st.data)) st' := by
  let env := A.envAt k g st.data
  obtain ⟨σ, -, hxp, h70, h71, kk, hkk, h81, -⟩ := hA.p.2.rt
  have hend := condsOk_head hhd hc
  rw [endC_eval (t24 hpre) hkk h71 h81] at hend
  have hk2 : kk + 2 < T := by simp only [decide_eq_false_iff_not] at hend; omega
  obtain ⟨e81, e82⟩ := σW_eval (env := env) h70 h81
  have hkeys : KeepsBase σW = true := by decide
  have hg : ∀ j, (j = 69 ∨ PBG j ∨ XPG j) → gOf σW env j = g j :=
    fun j hj => gOf_wake (by unfold WakeK; decide) env hj
  have e70 : gOf σW env 70 = wp := h70
  refine pub_edge hpre hS hpw hAs cB_std hA25 rfl hAd rfl hA24 (fun g => R.cut3_task g) (fun _ _ _ h => h.1) hA hm
    hpc hok hkeys hlim hg
    (blk_fresh hpre hS hxp.2.2 hpw hAs cB_std hA (fun j hj => gOf_base hkeys hj) (R.cut3_task _)
      (by rw [hg taskG (.inr (.inl (.inr (.inl rfl))))]; exact hA.p.2.task) rfl rfl rfl (by simp [cB, cut3, cut2])
      (by rw [hg 69 (.inl rfl)]; exact hxp.2.1) (Nat.succ_pos _) hk2 e82 (hA.kept.trans (hm.kept_ro hA.wf)))
    (fun q hq => ?_)
    (dispC_noBounds (List.drop_eq_nil_of_le (by simp [cB, cut3, cut2, alignB, constAl, consts_length])))
    fun σr _ hxp' => ⟨hxp', e70, h71, kk + 1, hk2, e81, e82⟩
  change q ∈ [((.var 69 : Sym), 25, (0 : Int)), (.bin .add .W64 (.var 70) (.var 81), 26, -24)] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact alias69 rfl _ _
  · exact alias_blk rfl e70 e81 e82

/-- **To `drain`** (`c782`) from a cut `A` of the loop (no ghost set; the cut's `XP`), the leaf's
writes `lim` the stack's or parker words. -/
theorem wake_end (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T)) {t : Fin 3}
    {A : Cut2} (hAs : Std A) (hA25 : A.rs[25]? = some (69, 640)) (hAd : A.dirty.tail = [(24, 0, 1), (25, 0, 640)])
    (hA24 : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) {Y : RtState → (Nat → BitVec 64) → MachineData → Prop}
    (hYp : ∀ σ g d, Y σ g d → XP σ0 m0 T sc.lines a t pool σ g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff) Y g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (c782 t.val).i)) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 [] A (c782 t.val) 26 Sy lim = true)
    (hlim : ∀ q ∈ lim, StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x → RecW σ0 T m0 x) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c782 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
        (XP σ0 m0 T sc.lines a t pool) g d)
      (gOf [] (A.envAt k g st.data)) st' :=
  pub_edge hpre hS hpw hAs cB_std hA25 rfl hAd rfl hA24 (fun g => R.cut3_task g) hYp hA hm hpc hok rfl hlim
    (fun _ _ => rfl) (fresh2_none (Nat.le_of_eq rfl))
    (fun q hq => by
      change q ∈ [((.var 69 : Sym), 25, (0 : Int))] at hq
      rw [List.mem_singleton] at hq
      subst hq
      exact alias69 rfl _ _)
    (dispC_noBounds (List.drop_eq_nil_of_le (by simp [cB, cut3, cut2, alignB, constAl, consts_length])))
    fun _ _ h => h

/-- **`PoolPub` across writes to the stack and parker words** (`PoolMid.write`: none of
`PoolReady`'s bytes), the runtime in place after them (`hrt`). -/
theorem PoolPub.write (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T)) {X : Nat → Prop}
    {σ : RtState} {d d' : DataMem} (h : PoolPub σ0 m0 T pool wp cell sc a X σ d) (hk : Kept d d')
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hR : ∀ x, W x → scratchRet m0 S x ∨ RecW σ0 T m0 x)
    (hrt : LiveApart σ d' ∧ GotSlots σ d') : PoolPub σ0 m0 T pool wp cell sc a X σ d' :=
  PoolMid.write hpre hpw h hk hs (fun q hq hf => (hR q hq).elim (fun h => (PoolFoot.not_stack hpre h hf).elim)
    fun hP => ((hP.not_foot hpre).2.2 hf).elim) hrt

/-- **A parked worker's writes** (`c1021`'s parker word, region 26 at ghost 83): a started worker's
(`RecW`). -/
theorem parker_lim {t : Nat} {g : Nat → BitVec 64} {kk : Nat} (hp : pAt σ0 T m0 kk g) {d : MachineData} {x : BitVec 64}
    (h : InLim ((c1021 t).envAt k g d) [(o0 + 1, 0, 4)] x) : RecW σ0 T m0 x := by
  obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hq
  change ((c1021 t).regions g)[26]? = some (b, sz) at hrb
  rw [R.regions_some (rfl : (c1021 t).rs[26]? = some (83, 4))] at hrb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
  have h1' : (g 83).toNat ≤ x.toNat := h1
  have h2' : x.toNat < (g 83).toNat + 4 := h2
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1' h2'
  exact hp i hi

/-- **`IN_TASK`'s byte is none that a dispatch writes besides its job's** (`wake_shared`). -/
theorem task_not_wake (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) :
    ¬WakeW σ0 T sc m0 (sc.tbs 0 + addrOf inTaskDtpoffLabel) := fun hP => by
  exact (wake_shared hpre hP).2.2.2 ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)),
    by unfold InRange; simp⟩

/-- **A started worker** (`c1013`'s leaf at `c1021`, its `Once` word `0`: `onceC` false): started at
the entry or since (`ArrKept.parker`), its parker word (`σK`) new and born (`last_fresh`: a started worker's, outer
memory, apart from the `Pool`: `RecW.not_foot`). -/
theorem c1013_c1021 (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T))
    (t : Fin 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c1013 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
        (XWL σ0 m0 T sc.lines a t pool wp (wAt wp)) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c1013 t.val).i (c1013 t.val).S).getD [])
    (hstop : l.stop = .at 1021) {st' : MachineState} (hm : Match ((c1013 t.val).envAt k g st.data) l.S st'.data)
    (hc : CondsOk ((c1013 t.val).envAt k g st.data) l.conds) (hpc : st'.pc = Host.addrOf (k + (c1021 t.val).i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c1021 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
        (XWL σ0 m0 T sc.lines a t pool wp (pAt σ0 T m0)) g d)
      (gOf σK ((c1013 t.val).envAt k g st.data)) st' := by
  have hall := okPool t.val t.isLt
  simp only [Bool.and_eq_true] at hall
  have h := List.all_eq_true.mp hall.1.1.1.1.1.2 l hl
  simp only [ok1013L, Bool.and_eq_true] at h
  have hok := h.2
  rw [hstop] at hok
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hok, hhd⟩ := hok
  let env := (c1013 t.val).envAt k g st.data
  obtain ⟨σ, hB, hxp, h70, h71, kk, hkk, h81, h82⟩ := hA.p.2.rt
  have h2 : 2 ≤ T := hxp.2.2
  have hpa := pre_poolAt hpre h2
  have hb26 : env.base 26 = wAddr wp (kk + 1) := by
    rw [Env.base_eq (R.regions_some (rfl : (c1013 t.val).rs[26]? = some (82, 17)))]; exact h82
  have hmw : ∀ i < 24, (st.data.dmem.get? (wAddr wp (kk + 1) + BitVec.ofNat 64 i)).isSome := fun i hi =>
    hA.kept _ (hpa.2.2.2.2.2.2.2.2.2.2.2.1 _ ⟨h2, .inr (.inl (wAddr_inRange hkk hi))⟩)
  /- the worker's `Once` word, `0`: started -/
  have hL : env.load (o0 + 1) 8 4 =
      BitVec.ofNat 64 (wordOf st.data.dmem (wAddr wp (kk + 1) + BitVec.ofNat 64 8) 4) := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, show o0 + 1 = 26 from rfl, hb26]
    rfl
  have hc1 : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load (o0 + 1) 8 4) (env.load (o0 + 1) 8 4))
      (BitVec.ofNat 64 0)) = false := condsOk_head hhd hc
  rw [hL, and32_self_apply (wordOf_lt' _ _ 4),
    eq32_ofNat (wordOf_lt' _ _ 4) (by decide)] at hc1
  simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
  have honceS : WordAt st.data.dmem (onceAddr wp (kk + 1)) 4 0 := by
    have e : onceAddr wp (kk + 1) = wAddr wp (kk + 1) + BitVec.ofNat 64 8 := by
      rw [wAddr, onceAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [e]
    refine ⟨fun i hi => ?_, hc1⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hmw _ (by omega)
  /- its parker word: started at the entry or since -/
  obtain ⟨hnw, hrec⟩ := hB.pool.arr.parker hpre h2 hkk honceS
  have e83 : gOf σK env 83 = parkerOf st.data.dmem wp (kk + 1) := by
    show BinOp.apply .add .W64 (env.load (o0 + 1) 0 8) (BitVec.ofNat 64 40) = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, show o0 + 1 = 26 from rfl, hb26, ProverX64V3Clmul.Trace.add_apply,
      BitVec.add_zero]
    rfl
  have hkeys : KeepsBase σK = true := by decide
  have hg : ∀ j, (j = 69 ∨ PBG j ∨ XPG j) → gOf σK env j = g j :=
    fun j hj => gOf_wake (by unfold WakeK; decide) env hj
  have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hin : ∀ i < 4, RecW σ0 T m0 (gOf σK env 83 + BitVec.ofNat 64 i) := fun i hi => by rw [e83]; exact hrec i hi
  have hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) (c1021 t.val) (gOf σK env) 26 :=
    last_fresh hpre hS (P := RecW σ0 T m0) (r := 26)
      (fun x hx hP => base_not_wake hpre hx hP.wake)
      (fun hP => task_not_wake hpre hP.wake) cB_std cB_std hA (fun j hj => gOf_base hkeys hj) (R.cut3_task _)
      (by rw [hg taskG (.inr (.inl (.inr (.inl rfl))))]; exact hA.p.2.task) rfl
      (R.regions_some (rfl : (c1021 t.val).rs[26]? = some (83, 4))) (by decide)
      (fun i hi => hk0 _ (by
        have := (wake_free hpre (hin i hi).wake).2.1
        unfold Unm at this
        exact Option.isSome_iff_ne_none.mpr fun h => this (by rw [h]; rfl)))
      (by rw [e83]; exact hnw) hin
      (fun r2 b2 n2 h1 hlt hb2 => by
        obtain rfl : r2 = 25 := by omega
        change ((c1021 t.val).regions (gOf σK env))[25]? = some (b2, n2) at hb2
        rw [R.regions_some (rfl : (c1021 t.val).rs[25]? = some (69, 640)), hg 69 (.inl rfl), hxp.2.1] at hb2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
        exact LayoutTables.apart_of_sep (Q := RecW σ0 T m0) (by decide) (by decide) hin
          fun i hi hP => (hP.not_foot hpre).1 (inRange_add_self (show i < poolBytes from hi)))
      (fun h => absurd (by simp [cB, cut3, cut2]) h)
      fun _ i hi => .inl (.inr (.inr (.inr (.inr (hin i hi).wake))))
  refine pub_edge hpre hS hpw cB_std cB_std rfl rfl rfl rfl (fun g => R.cut3_task g) (fun g => R.cut3_task g)
    (fun _ _ _ h => h.1) hA hm hpc hok hkeys (fun q hq => by cases hq) hg hfr (fun q hq => ?_)
    (dispC_noBounds (List.drop_eq_nil_of_le (by simp [cB, cut3, cut2, alignB, constAl, consts_length])))
    fun σr _ hxp' => ⟨hxp', h70, h71, kk, hkk, h81, hin⟩
  change q ∈ [((.var 69 : Sym), 25, (0 : Int)), (.var 89, 26, -40)] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact alias69 rfl _ _
  · rw [Env.base_eq (R.regions_some (rfl : (c1021 t.val).rs[26]? = some (83, 4)))]
    show env.load (o0 + 1) 0 8 = BinOp.apply .add .W64 (env.load (o0 + 1) 0 8) (BitVec.ofNat 64 40) +
      BitVec.ofInt 64 (-40)
    rw [ProverX64V3Clmul.Trace.add_apply, BitVec.add_assoc,
      show BitVec.ofNat 64 40 + BitVec.ofInt 64 (-40) = 0#64 by decide, BitVec.add_zero]

/-- **The futex wake** (`c1021`'s call of `syscall(202, parker, 129, 1)`, its leaf's writes the
return slot and the parker word): `FutexWakeSpec`, whose callee writes only its scratch stack
(`NoEffectPost`); to `c1032` with no worker's block. -/
theorem c1021_c1032 (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T))
    {Sm : Nat} (hSm : Sm + 3200 ≤ S) (hfw : FutexWakeSpec Sm) (t : Fin 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c1021 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
        (XWL σ0 m0 T sc.lines a t pool wp (pAt σ0 T m0)) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c1021 t.val).i (c1021 t.val).S).getD [])
    (hstop : l.stop = .call "syscall" 1032) {st1 : MachineState}
    (hm : Match ((c1021 t.val).envAt k g st.data) l.S st1.data)
    (hpc : Stop.Ok ((c1021 t.val).envAt k g st.data) k st1 (.call "syscall" (c1032 t.val).i)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c1032 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
        (XWL σ0 m0 T sc.lines a t pool wp fun _ _ => True) g d)
      (gC [] [] [] ((c1021 t.val).envAt k g st.data) st2.data) st2) st1 := by
  have hall := okPool t.val t.isLt
  simp only [Bool.and_eq_true] at hall
  have h := List.all_eq_true.mp hall.1.1.1.1.2 l hl
  simp only [ok1021L, Bool.and_eq_true] at h
  have hok := h.2
  rw [hstop] at hok
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hok, hrsp⟩, hrdi⟩, hrdx⟩ := hok
  let env := (c1021 t.val).envAt k g st.data
  have hb := hA.p.1
  obtain ⟨σ, -, hxp, h70, h71, kk, hkk, h81, hp⟩ := hA.p.2.rt
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call cB_std hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hdf1 : st1.data.df = false := hm.df.trans hb.df
  have hso := hm.sameOutside_within hA.wf (E.writes_of_call hok)
  /- the leaf's writes: the return slot (the stack), the parker word -/
  have hR : ∀ x, InLim env [(9, 0, 8), (o0 + 1, 0, 4)] x → scratchRet m0 S x ∨ RecW σ0 T m0 x := by
    intro x ⟨q, hq, hx⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl (E.stackLim_scratch hpre hS cB_std hA.fixed hb (lim := [(9, 0, 8)])
        (fun q' hq' => by rw [List.mem_singleton.mp hq']; rfl) ⟨_, List.mem_singleton_self _, hx⟩)
    · exact .inr (parker_lim hp ⟨_, List.mem_singleton_self _, hx⟩)
  have hRF : ∀ x, InLim env [(9, 0, 8), (o0 + 1, 0, 4)] x → scratchRet m0 S x ∨ HeapFree σ0 m0 T sc a x :=
    fun x hx => (hR x hx).imp_right fun h => wake_free hpre h.wake
  have hstk : ∀ y, scratch st1.data Sm y → scratchRet m0 S y := fun y hy =>
    (callee_stack hpre hSm hb.loc hr (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))).1
  have hrdi' : (reg st1.data .rdi).toNat = 202 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; rfl
  have hrdx' : (reg st1.data .rdx).toNat = 129 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]; rfl
  refine pcall hpre hS cB_std cB_std hA hm hpc hfw
    ⟨⟨callee_stackOk hpre hSm hb.loc hr hk0, hrdi', .inr hrdx'⟩, hdf1⟩ hok rfl rfl (fun q hq => ?_)
    (Rc := scratch st1.data Sm) fun st2 ⟨⟨hsoS, hsv⟩, hdf2⟩ => ?_
  · simp [cB, cut3, cut2] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inr fun x h st2 => .inl (R.task_dirty (R.cut3_task g) (R.cut3_task _)
        (show (24, 0, 1) ∈ (c1032 t.val).dirty by simp [c1032, dispC, cB, cut3, cut2]) rfl h)
    · exact .inr fun x h st2 => .inl (pool_dirty rfl rfl (by simp [cB, cut3, cut2]) rfl le_rfl h)
    · exact .inl rfl
    · exact .inr fun x h _ => .inr (.inl (.inr (.inr (.inr (.inl (WakeW.poolMem hpre
        (parker_lim hp h).wake))))))
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2
  refine ⟨⟨fun x hx => hsoS x fun h => hx (.inr (.inl h)), fun x h => .inl (callee_out hpre hSm hb.loc hr h),
    fun r b n hbr i hi => E.callee_apart hpre hSm cB_std hA hr (fun r hrb h8 h9 b n hbr i hi => ?_) hbr hi,
    hk2, fun r hr => hsv.1 r hr⟩, fresh2_none (Nat.le_of_eq rfl), fun q hq => ?_,
    dispC_noBounds (List.drop_eq_nil_of_le (by simp [cB, cut3, cut2, alignB, constAl, consts_length])), hdf2, ?_⟩
  · obtain rfl : r = 26 := by simp [cB, cut3, cut2, o0] at hrb; omega
    change ((c1021 t.val).regions g)[26]? = some (b, n) at hbr
    rw [R.regions_some (rfl : (c1021 t.val).rs[26]? = some (83, 4))] at hbr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
    exact (wake_shared hpre (hp i hi).wake).1
  · change q ∈ [((.var 69 : Sym), 25, (0 : Int))] at hq
    rw [List.mem_singleton] at hq
    subst hq
    exact alias69 rfl _ _
  · have hb1 : Base m0 g st1.data := Base.next (fun _ _ => rfl) hb hdf1
    have hso2 : SameOutside st1.data.dmem st2.data.dmem (scratch st1.data Sm) := hsoS
    have h1 : PBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
        (XWL σ0 m0 T sc.lines a t pool wp (pAt σ0 T m0)) g st1.data :=
      hA.p.2.frameF hpre hb1 (fun _ _ => rfl) hso hk1 hRF fun σr hB hy =>
        ⟨fun hrt => hB.pool.write hpre hpw hk1 hso hR hrt.2.1,
          XP.frameF hpre hB hy.1 (fun _ _ => rfl) hso hk1 hRF, hy.2⟩
    exact h1.frameF hpre (Base.next (fun _ _ => rfl) hb hdf2) (fun _ _ => rfl) hso2 hk2 (fun x hx => .inl (hstk x hx))
      fun σr hB ⟨hxp1, e70, e71, kk', hkk', e81', _⟩ =>
        ⟨fun hrt => hB.pool.write hpre hpw hk2 hso2 (fun x hx => .inl (hstk x hx)) hrt.2.1,
        XP.frameF hpre hB hxp1 (fun _ _ => rfl) hso2 hk2 (fun x hx => .inl (hstk x hx)), e70, e71, kk', hkk', e81', trivial⟩

end

end

end ProverAsm.Bus.X64.Products.BL
