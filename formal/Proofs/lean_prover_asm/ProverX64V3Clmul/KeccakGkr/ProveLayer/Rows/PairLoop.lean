module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairStep
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairTabs
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Facts
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairWalks

/-!
# The position rounds of `prove_layer`: the loop over the pairs (x86-64)

`pair_loop`: from the loop's head with no sum, after `half` pairs, to 9020, the four sums those of `localRound`'s coefficients.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Pair

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Commit.X64.RunLayers (At2.learnAll learnOk)
open ProverAsm.Model.KeccakGkr.Layer (LocalEntry localPair zeroEntry)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open LeanVM.Parameters LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The sum of the first `p` pairs' coefficients `j`. -/
def acc (κ : E) (t : Array LocalEntry) (p j : Nat) : E := (sumCoeffs 4 p fun q ↦ localPair κ (t.getD (2 * q) zeroEntry) (t.getD (2 * q + 1) zeroEntry)).getD j 0

/-- The ghosts that the loop keeps. -/
def kept (j : Nat) : Prop := (j < 100 ∨ 124 ≤ j ∧ j < 127) ∧ j ≠ 18 ∧ j ≠ 55 ∧ j ≠ 70

/-- **At the loop's head or its end after `p` pairs** of the tables `t` at the ghost `54`; the loop started with the memory `d0` and the ghosts `g0`. -/
structure HP [Kraken.Labels] (c : LCall) (x : Rx) (κ : E) (t : Array LocalEntry) (d0 : DataMem) (g0 : Nat → BitVec 64) (p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  run : x.Run c d
  df : d.df = false
  low : ∀ j, kept j → g j = g0 j
  off : g 55 = BitVec.ofNat 64 (192 * p)
  sums : ∀ j < 4, inG g (20 + j) = toF (acc κ t p j)
  ch : SameOutside d0 d.dmem (InRange c.l 74480)

/-- **What the loop needs**: the tables are in a block of the run, an even number of entries. -/
structure HypP [Kraken.Labels] (c : LCall) (x : Rx) (κ : E) (t : Array LocalEntry) (half : Nat) (d0 : DataMem) (g0 : Nat → BitVec 64) : Prop where
  size : t.size = 2 * half
  small : 192 * half < 2 ^ 63
  blk : ∃ b ∈ x.bl, b.1 = g0 54 ∧ 192 * half ≤ b.2
  tab : TabAt d0 (g0 54) t
  kap : inG g0 8 = toF κ
  stop : g0 56 = BitVec.ofNat 64 (192 * half)

end

section

/-- The head with the regions. -/
def σI : List (Nat × Sym) := [(18, .label tabL), (70, .bin .add .W64 (.var 54) (.var 55))]

theorem kI : edgeT σI c8408 c8408' 1 c8408.S [] alP [alignFact 2 16] = true := by decide +kernel

theorem lI : learnOk c8408' pairW = true := by decide +kernel

theorem kN : edgeT σN c8956 c8408 1 w8956.S0 limF [] [] = true := by decide +kernel

theorem kE : edgeT σE c8956 c9020 1 w8956.S0 limF [] [] = true := by decide +kernel

/-- What the last edges keep. -/
def keepsC (σ : List (Nat × Sym)) : Bool := (List.range 127).all fun j ↦ (decide (100 ≤ j) && decide (j < 124)) || j == 55 || decide (sv σ j = .var j)

theorem kkN : keepsC σN = true ∧ sv σN 55 = .bin .add .W64 (.lit 192) (.var 55) := by decide +kernel

theorem kkE : keepsC σE = true ∧ sv σE 55 = .bin .add .W64 (.lit 192) (.var 55) := by decide +kernel

theorem pairW_known : pairW.all (fun w ↦ decide (⟨w.1, w.2.1, 8, .var w.2.2⟩ ∈ c8408P.S.known)) = true := by decide +kernel

end

public section

variable [Host] {k : Nat} {c : LCall} {x : Rx} {κ : E} {t : Array LocalEntry} {half : Nat} {d0 : DataMem} {g0 g : Nat → BitVec 64} {st : MachineState} {p : Nat}

/-- **The code of a pair.** -/
theorem pair_code (hp : Placed code k) (he : LEntry c) {dd : DataMem} {g1 : Nat → BitVec 64} (hA : TAt k c c8408P (PT c x (elP g1) 70 0 dd g1 []) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', TAt k c c8956 (PT c x (elP g1) 70 0 dd g1 e8956) g' st') st := by
  have ho : ∀ a, InRange (g1 70) 0 a → Own c x.bl a := fun a h ↦ absurd h (Nat.not_lt_zero _)
  have hD := den_D g1
  refine (hA.stage hp he hD ho (by decide) w8408 s8459 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8459 s8486 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8486 s8512 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8512 s8536 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8536 s8559 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8559 s8582 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8582 s8598 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8598 s8621 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8621 s8659 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8659 s8699 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8699 s8746 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8746 s8773 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8773 s8804 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8804 s8845 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8845 s8867 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w8867 s8901 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  exact hA.stage hp he hD ho (by decide) w8901 s8956 (by decide)

omit [Host] in
theorem acc_succ (κ : E) (t : Array LocalEntry) (p j : Nat) :
    acc κ t (p + 1) j = acc κ t p j + (localPair κ (t.getD (2 * p) zeroEntry) (t.getD (2 * p + 1) zeroEntry)).getD j 0 := by
  unfold acc
  rw [ProverAsm.Model.Gkr.sumCoeffs_succ, ProverAsm.Model.Gkr.getD_addCoeffs]

/-- **The entries of a pair get their ghosts.** -/
theorem pair_enter (he : LEntry c) (hl : ProverAsm.Contract.Prove.EntryImage.LinkOk ProverAsm.Contract.Prove.EntryImage.proveImageAll) (H : HypP c x κ t half d0 g0) (hph : p < half)
    (hA : TAt k c c8408 (HP c x κ t d0 g0 p) g st) : ∃ g1, TAt k c c8408P (fun _ _ ↦ True) g1 st ∧ (∀ j, (j < 100 ∨ 124 ≤ j) → j ≠ 18 → j ≠ 70 → g1 j = g j) ∧
      ∀ j < 4, (coP g1 j).toE = (localPair κ (t.getD (2 * p) zeroEntry) (t.getD (2 * p + 1) zeroEntry)).getD j 0 := by
  obtain ⟨b, hb, hb1, hb2⟩ := H.blk
  have hP := hA.p
  have hsm := H.small
  have g54 : g 54 = b.1 := (hP.low 54 (by unfold kept; decide)).trans hb1.symm
  -- The regions: the two entries and the reduction's table.
  let E := c8408.envAt k g st.data
  have hw := hP.run.blk he hb (o := 192 * p) (n := 192) (by decide) (by omega)
  obtain ⟨r1, r2, r3, r4⟩ := hP.run.redTab he hl
  have v70 : gOf σI E 70 = b.1 + BitVec.ofNat 64 (192 * p) := by
    show g 54 + g 55 = _
    rw [g54, hP.off]
  have v18 : gOf σI E 18 = addrOf ".LCPI228_3" := rfl
  have vlow : ∀ j, j ≠ 18 → j ≠ 70 → gOf σI E j = g j := fun j h1 h2 ↦ gOf_ne fun q hq ↦ by
    simp only [σI, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h1
    · exact h2
  have hf1 : Fixed (blank c) 74472 (gOf σI E) := hA.fixed.of_low fun j hj ↦ vlow j (by omega) (by omega)
  have hr1 : RegsAt c st.data c8408' (gOf σI E) := RegsAt.ro (rs := [(70, 192), (18, 16)]) rfl (by decide) fun e he' ↦ by
    rcases List.mem_cons.mp he' with rfl | he'
    · show Reg1 c.dc st.data (gOf σI E 70, 192)
      rw [v70]; exact hw.1
    · rw [List.mem_singleton] at he'
      subst he'
      exact r1
  have hA1 : TAt k c c8408' (fun g' d ↦ ∀ j, (j < 100 ∨ 124 ≤ j) → j ≠ 18 → j ≠ 70 → g' j = g j) (gOf σI E) st :=
    hA.edge (B := c8408') he hA.m hA.pc kI (hr1.fresh he hf1 (by decide)) (fun q hq ↦ by
      rcases List.mem_cons.mp hq with rfl | hq
      · show gOf σI E 54 + gOf σI E 55 = gOf σI E 70 + 0#64
        rw [vlow 54 (by decide) (by decide), vlow 55 (by decide) (by decide), v70, g54, hP.off, BitVec.add_zero]
      · rw [List.mem_singleton] at hq
        subst hq
        exact (BitVec.add_zero _).symm) (fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      show ((gOf σI E 18 + 0#64) &&& 15#64).toNat < 1
      rw [v18, BitVec.add_zero, BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega) fun j _ h1 h2 ↦ vlow j h1 h2
  -- The entries' words get their ghosts.
  obtain ⟨g1, hA2, hg1⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) pairW hA1 lI fun g' hg' j hj h1 h2 ↦ (hg' j fun w hw e ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hi
    have e : j = 100 + i := e
    omega).trans (vlow j h1 h2)
  have hP2 : ∀ j, (j < 100 ∨ 124 ≤ j) → j ≠ 18 → j ≠ 70 → g1 j = g j := hA2.p
  have gne : ∀ j, j < 100 → g1 j = gOf σI E j := fun j hj ↦ hg1 j fun w hw e ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have e : j = 100 + i := e
    omega
  have hA3 : TAt k c c8408P _ g1 st := TAt.know (A := c8408L) hA2 (ws := tabW) fun w hw i hi ↦ by
    have hb2' : (c8408L.envAt k g1 st.data).base 2 = addrOf ".LCPI228_3" := (gne 18 (by decide)).trans v18
    rcases List.mem_cons.mp hw with rfl | hw
    · show st.data.dmem.get? ((c8408L.envAt k g1 st.data).base 2 + BitVec.ofNat 64 (0 + i)) = _
      rw [hb2', Nat.zero_add]; exact r3 i hi
    · rw [List.mem_singleton] at hw
      subst hw
      show st.data.dmem.get? ((c8408L.envAt k g1 st.data).base 2 + BitVec.ofNat 64 (8 + i)) = _
      rw [hb2']; exact r4 i hi
  -- The ghosts are the entries' elements.
  have hsame : ∀ q, InRange b.1 b.2 q → st.data.dmem.get? q = d0.get? q := fun q hq ↦ hP.ch q fun hf ↦ (hP.run.block_off he hb hq).1 (frame_ret he hf)
  have hbs : (c8408P.envAt k g1 st.data).base 1 = b.1 + BitVec.ofNat 64 (192 * p) := (gne 70 (by decide)).trans v70
  have hkn : ∀ i < 24, ∀ o < 8, st.data.dmem.get? (b.1 + BitVec.ofNat 64 (192 * p + 8 * i + o)) = some (Sym.byteOf (g1 (100 + i)) o) := fun i hi o ho ↦ by
    have hm : (1, 8 * i, 100 + i) ∈ pairW := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have := hA3.m.known _ (of_decide_eq_true (List.all_eq_true.mp pairW_known _ hm)) o ho
    rw [show (c8408P.envAt k g1 st.data).base 1 = _ from hbs, BitVec.add_assoc, ← BitVec.ofNat_add, show 192 * p + (8 * i + o) = 192 * p + 8 * i + o by omega] at this
    exact this
  have hsz := H.size
  have hnw : b.1.toNat + b.2 ≤ 2 ^ 64 := (hP.run.frame.2.2.1.2.2 b (hP.run.blocks b hb).1).2.1
  have hent : ∀ q < 2, EntryAt st.data.dmem (b.1 + BitVec.ofNat 64 (192 * p + 96 * q)) (t.getD (2 * p + q) zeroEntry) := fun q hq ↦ by
    have := H.tab (2 * p + q) (by omega)
    rw [← hb1, show 96 * (2 * p + q) = 192 * p + 96 * q by omega] at this
    exact this.congr fun i hi ↦ hsame _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ProverX64V3Clmul.KeccakGkr.Prove.inRange_of_lt _ (by omega))
  have hin : ∀ {q j : Nat} {y : LeanVM.Parameters.E}, q < 2 → j < 4 → ElemAt st.data.dmem (b.1 + BitVec.ofNat 64 (192 * p + 96 * q) + BitVec.ofNat 64 (24 * j)) y → inG g1 (4 * q + j) = toF y := fun {q j y} hq hj hy ↦
    elem_ghost hy fun n hn o ho ↦ by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 192 * p + 96 * q + (24 * j + (8 * n + o)) = 192 * p + 8 * (3 * (4 * q + j) + n) + o by omega]
      rw [hkn _ (by omega) o ho, show 100 + (3 * (4 * q + j) + n) = 100 + 3 * (4 * q + j) + n by omega]
  have h0 := (hent 0 (by decide)).el
  have h1 := (hent 1 (by decide)).el
  have hk8 : inG g1 8 = toF κ := by
    rw [← H.kap]
    show (⟨g1 124, g1 125, g1 126⟩ : ProverAsm.FieldE.F192) = ⟨g0 124, g0 125, g0 126⟩
    rw [hP2 124 (by omega) (by omega) (by omega), hP2 125 (by omega) (by omega) (by omega), hP2 126 (by omega) (by omega) (by omega),
      hP.low 124 (by unfold kept; decide), hP.low 125 (by unfold kept; decide), hP.low 126 (by unfold kept; decide)]
  have hco : ∀ j < 4, (coP g1 j).toE = _ := fun j hj ↦ coP_eq (hin (q := 0) (j := 0) (by decide) (by decide) h0.1) (hin (q := 0) (j := 1) (by decide) (by decide) h0.2.1)
    (hin (q := 0) (j := 2) (by decide) (by decide) h0.2.2.1) (hin (q := 0) (j := 3) (by decide) (by decide) h0.2.2.2) (hin (q := 1) (j := 0) (by decide) (by decide) h1.1)
    (hin (q := 1) (j := 1) (by decide) (by decide) h1.2.1) (hin (q := 1) (j := 2) (by decide) (by decide) h1.2.2.1) (hin (q := 1) (j := 3) (by decide) (by decide) h1.2.2.2) hk8 hj
  exact ⟨g1, hA3.facts trivial, hP2, hco⟩

/-- **What the last leaf of a pair leaves.** -/
private theorem pair_out (he : LEntry c) {g1 g5 : Nat → BitVec 64} {st5 st6 : MachineState} {σ : List (Nat × Sym)} (hP : HP c x κ t d0 g0 p g st.data)
    (hP2 : ∀ j, (j < 100 ∨ 124 ≤ j) → j ≠ 18 → j ≠ 70 → g1 j = g j) (hco : ∀ j < 4, (coP g1 j).toE = (localPair κ (t.getD (2 * p) zeroEntry) (t.getD (2 * p + 1) zeroEntry)).getD j 0)
    (hA5 : TAt k c c8956 (PT c x (elP g1) 70 0 st.data.dmem g1 e8956) g5 st5) (hm : Match (c8956.envAt k g5 st5.data) w8956.S0 st6.data) (hk : keepsC σ = true)
    (h55 : sv σ 55 = .bin .add .W64 (.lit 192) (.var 55)) (hs : sumsOk σ e8956 = true) : HP c x κ t d0 g0 (p + 1) (gOf σ (c8956.envAt k g5 st5.data)) st6.data := by
  have hP5 := hA5.p
  obtain ⟨hR, hS, -, hdf⟩ := hA5.leaf he hP5.run hm (by decide) (lim := limF) (by decide) (by decide +kernel) fun q ⟨w, hw, _⟩ ↦ by
    have : limF.filter (·.1 != 0) = [] := by decide
    rw [this] at hw; cases hw
  refine ⟨hR, hdf.trans hP5.df, fun j hj ↦ ?_, ?_, fun j hj ↦ ?_, ?_⟩
  · obtain ⟨hj1, hj2, hj3, hj4⟩ := hj
    have hlt : j < 127 := by omega
    have := List.all_eq_true.mp hk j (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    have hsv : sv σ j = .var j := this.resolve_left (by omega)
    unfold gOf
    rw [hsv]
    exact (hP5.low j (by omega)).trans ((hP2 j (by omega) hj2 hj4).trans (hP.low j ⟨hj1, hj2, hj3, hj4⟩))
  · unfold gOf
    rw [h55]
    show 192#64 + g5 55 = _
    rw [hP5.low 55 (by decide), hP2 55 (by omega) (by omega) (by omega), hP.off, show (192#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl, ← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  · have hg20 : inG g1 (20 + j) = toF (acc κ t p j) := by
      rw [← hP.sums j hj]
      show (⟨g1 (100 + 3 * (20 + j)), g1 (101 + 3 * (20 + j)), g1 (102 + 3 * (20 + j))⟩ : ProverAsm.FieldE.F192) = ⟨g (100 + 3 * (20 + j)), g (101 + 3 * (20 + j)), g (102 + 3 * (20 + j))⟩
      rw [hP2 _ (by omega) (by omega) (by omega), hP2 _ (by omega) (by omega) (by omega), hP2 _ (by omega) (by omega) (by omega)]
    rw [sums_step (g := g1) hs hP5.tab hj, hg20, acc_succ, ← hco j hj]
    rfl
  · refine (hP.ch.trans (hP5.ch.trans hS)).mono fun q hq ↦ ?_
    rcases hq with hq | (hq | hq) | ⟨w, hw, b', sz, hb', q1, q2⟩
    · exact hq
    · exact hq
    · exact absurd hq (Nat.not_lt_zero _)
    · rw [show limF = [(0, 48, 1504)] from rfl, List.mem_singleton] at hw
      subst hw
      have hb' : (c8956.regions g5)[0]? = some (b', sz) := hb'
      rw [reg0 hA5.fixed (by decide)] at hb'
      cases hb'
      unfold InRange
      bv_omega

omit [Host] in
private theorem sums_ok : sumsOk σN e8956 = true ∧ sumsOk σE e8956 = true := by
  have h : (sumsOk σN e8956 && sumsOk σE e8956) = true := tabs_end pairTabs 17 rfl
  exact Bool.and_eq_true_iff.mp h

/-- **One pair.** -/
theorem pair_step (hp : Placed code k) (he : LEntry c) (hl : ProverAsm.Contract.Prove.EntryImage.LinkOk ProverAsm.Contract.Prove.EntryImage.proveImageAll) (H : HypP c x κ t half d0 g0) (hph : p < half)
    (hA : TAt k c c8408 (HP c x κ t d0 g0 p) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (p + 1 < half ∧ TAt k c c8408 (HP c x κ t d0 g0 (p + 1)) g' st') ∨ (p + 1 = half ∧ TAt k c c9020 (HP c x κ t d0 g0 (p + 1)) g' st')) st := by
  have hP := hA.p
  have hsm := H.small
  obtain ⟨g1, hA3, hP2, hco⟩ := pair_enter he hl H hph hA
  refine (pair_code hp he (hA3.facts ⟨hP.run, hP.df, fun _ _ ↦ rfl, look_nil, SameOutside.refl _ _⟩)).bind fun st5 ⟨g5, hA5⟩ ↦ ?_
  have hP5 := hA5.p
  have hcond : ((SBool.cmp .eq .W64 (.var 56) (.bin .add .W64 (.lit 192) (.var 55))).not).eval (c8956.envAt k g5 st5.data) = decide (¬ 192 * half = 192 + 192 * p) := by
    refine nv_not (nv_eq ?_ (nv_add (nv_lit 192) ?_) (by omega) (by omega))
    · show g5 56 = _
      rw [hP5.low 56 (by decide), hP2 56 (by omega) (by omega) (by omega), hP.low 56 (by unfold kept; decide)]; exact H.stop
    · show g5 55 = _
      rw [hP5.low 55 (by decide), hP2 55 (by omega) (by omega) (by omega), hP.off]
  refine hA5.walk hp w8956 ⟨trivial, trivial, trivial⟩ ⟨fun st6 ⟨hm, hc, hpc⟩ ↦ ?_, fun st6 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have := hcond.symm.trans hc.1
    have hne := of_decide_eq_true this
    exact .done _ ⟨_, .inl ⟨by omega, hA5.edge (B := c8408) he hm hpc kN (fresh2_none (by decide)) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (pair_out he hP hP2 hco hA5 hm kkN.1 kkN.2 sums_ok.1)⟩⟩
  · have := hcond.symm.trans hc.1
    have hne := of_decide_eq_false this
    exact .done _ ⟨_, .inr ⟨by omega, hA5.edge (B := c9020) he hm hpc kE (fresh2_none (by decide)) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (pair_out he hP hP2 hco hA5 hm kkE.1 kkE.2 sums_ok.2)⟩⟩

/-- **The loop.** -/
theorem pair_loop (hp : Placed code k) (he : LEntry c) (hl : ProverAsm.Contract.Prove.EntryImage.LinkOk ProverAsm.Contract.Prove.EntryImage.proveImageAll) (H : HypP c x κ t half d0 g0) :
    ∀ n {p g st}, half = p + 1 + n → TAt k c c8408 (HP c x κ t d0 g0 p) g st → Eventually (step1 Host.exe) (fun st' ↦ ∃ g', TAt k c c9020 (HP c x κ t d0 g0 half) g' st') st
  | 0, p, g, st, hn, hA => (pair_step hp he hl H (by omega) hA).mono fun st' ⟨g', h⟩ ↦ h.elim (fun h ↦ absurd h.1 (by omega)) fun h ↦ ⟨g', h.1 ▸ h.2⟩
  | n + 1, p, g, st, hn, hA => (pair_step hp he hl H (by omega) hA).bind fun st' ⟨g', h⟩ ↦ h.elim (fun h ↦ pair_loop hp he hl H n (p := p + 1) (by omega) h.2) fun h ↦ absurd h.1 (by omega)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Pair

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Pair.pair_loop
