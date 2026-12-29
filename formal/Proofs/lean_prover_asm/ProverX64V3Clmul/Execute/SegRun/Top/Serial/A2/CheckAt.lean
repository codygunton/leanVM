module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Numbers
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Checks
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Going

/-!
# `segments::run`'s part a2 (x86-64): a check of an iteration at its template

- `frT`: the frame's words that every template of the part keeps, `frG` their ghosts;
- `ChkG`: the numbers of the pass in the ghosts; `ChkI`: the facts at 1123;
- `chk_of_checks`: the cut's facts `Checks` give the template `chk` with `ChkI`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount reach)
open ProverX64V3Clmul.Hints (GPowHdr get?_of_wordAt byteOf_eq')
open ProverX64V3Clmul.Execute.SegRun (PredAt ArgsAt)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore)

@[expose] public section

/-- **The frame's words that the part's templates keep**: offset, size, ghost. -/
def frT : List (Nat × Nat × Nat) :=
  [(128, 8, 200), (72, 8, 201), (480, 8, 203), (256, 8, 204), (7, 1, 205), (48, 8, 206), (136, 8, 318), (328, 8, 207),
    (336, 8, 208), (344, 8, 209), (352, 8, 210), (360, 8, 211), (368, 8, 212), (376, 8, 213), (384, 8, 214), (392, 8, 215),
    (400, 8, 216), (408, 8, 217), (416, 8, 218), (112, 8, 202)]

/-- The ghosts of the frame's words, `R` the frame, memory `d`. -/
def frG (R : BitVec 64) (d : DataMem) (j : Nat) : BitVec 64 :=
  match frT.find? (·.2.2 == j) with
  | some q => BitVec.ofNat 64 (wordOf d (R + BitVec.ofNat 64 q.1) q.2.1)
  | none => 0

/-- The function's own blocks at the check: the prediction's `Vec`s, `frame1`'s buffer. -/
abbrev chkOwn (hc hd ha : VecHdr) (fb : List Region) : List Region := hc.block 8 ++ hd.block 8 ++ ha.block 48 ++ fb

/-- **The pass's numbers in the ghosts.** -/
structure ChkG [Host] (c : Ctx) (p : Prediction Arg) (n : Nat) (fb : List Region) (g : Nat → BitVec 64) : Prop where
  base : BaseG c (itOf c) g
  g200 : g 200 = BitVec.ofNat 64 (2 + 2 ^ 32 * p.pc)
  g201 : g 201 = BitVec.ofNat 64 (segmentCount n c.threads)
  g202 : g 202 = BitVec.ofNat 64 n
  g203 : g 203 = BitVec.ofNat 64 (n - 6)
  g204 : g 204 = BitVec.ofNat 64 (reach p n)
  g219 : g 219 = BitVec.ofNat 64 p.stream
  flag0 : (g 205).toNat % 256 = 0 → ∃ b : Region, fb = [b] ∧ g 206 = b.1
  flag1 : (g 205).toNat % 256 ≠ 0 → fb = []

/-- **The facts at 1123**, iteration `k`'s check next at `u`. -/
def ChkI [Host] (c : Ctx) (p : Prediction Arg) (n : Nat) (hc hd ha : VecHdr) (fb : List Region) (k : Nat) (u :
    WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ChkG c p n fb g ∧ g 220 = BitVec.ofNat 64 k ∧ m.df = false ∧ ∃ bl σ tb, PCore c u es bl (chkOwn hc hd ha fb) tb σ m.dmem ∧
    PredAt m.dmem (c.R + 328#64) hc hd p ∧ ArgsAt m.dmem (c.R + 384#64) ha p.args

end

public section

variable [Host] {c : Ctx} {p : Prediction Arg} {n k : Nat} {fb : List Region} {g g' : Nat → BitVec 64}

omit [Host] in
/-- The prediction's `Vec`s are the function's own. -/
theorem chkOwn_sub {hc hd ha : VecHdr} : hc.block 8 ⊆ chkOwn hc hd ha fb ∧ hd.block 8 ⊆ chkOwn hc hd ha fb ∧
    ha.block 48 ⊆ chkOwn hc hd ha fb :=
  ⟨fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)),
    fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)),
    fun _ h ↦ List.mem_append_left _ (List.mem_append_right _ h)⟩

/-- The pass's numbers at other ghosts. -/
theorem ChkG.congr (h : ChkG c p n fb g) (hg : ∀ j < 220, g' j = g j) : ChkG c p n fb g' where
  base := Merge.baseG_of_low h.base fun j hj ↦ hg j (by omega)
  g200 := (hg 200 (by decide)).trans h.g200
  g201 := (hg 201 (by decide)).trans h.g201
  g202 := (hg 202 (by decide)).trans h.g202
  g203 := (hg 203 (by decide)).trans h.g203
  g204 := (hg 204 (by decide)).trans h.g204
  g219 := (hg 219 (by decide)).trans h.g219
  flag0 := by rw [hg 205 (by decide), hg 206 (by decide)]; exact h.flag0
  flag1 := by rw [hg 205 (by decide)]; exact h.flag1

omit [Host] in
/-- The templates' words are `frT`'s. -/
theorem chkW_eq : chkW ++ [nW] = frT.map fun q ↦ (⟨0, q.1 + 8, q.2.1, .var q.2.2⟩ : Write) := rfl

omit [Host] in
/-- A ghost of the frame's words. -/
theorem frG_eq {R : BitVec 64} {d : DataMem} : ∀ q ∈ frT, frG R d q.2.2 = BitVec.ofNat 64 (wordOf d (R + BitVec.ofNat
    64 q.1) q.2.1) := by
  have key : ∀ q ∈ frT, frT.find? (·.2.2 == q.2.2) = some q := by decide
  intro q hq
  unfold frG
  rw [key q hq]

omit [Host] in
/-- The words are in the frame. -/
theorem frT_in : ∀ q ∈ frT, q.1 + q.2.1 ≤ 2448 ∧ q.1 < 2448 ∧ q.2.1 ≤ 8 := by decide

/-- **The cut's facts give the template.** -/
theorem chk_of_checks {s t u : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hL : Layout c) (h : Checks c k s t u p n es' bl own σ tb st) :
    ∃ hc hd ha fb g, At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u (c.es0 ++ es')) g st c.rel := by
  obtain ⟨it, hs⟩ := h.slots
  obtain rfl := h.site.it_eq hs
  obtain ⟨hc, hd, ha, fb, hP, hA, rfl, f, hf, hf0, hf1⟩ := h.pred
  -- the ghosts: the frame's words, the registers, ZMM0's lanes
  obtain ⟨f0, hf0'⟩ : ∃ f0 : Nat → BitVec 64, f0 = fun j ↦ if j = 219 then BitVec.ofNat 64 p.stream else
      if j = 220 then BitVec.ofNat 64 k else if 319 ≤ j then lane64 (st.data.zmms.get512 .mm0) (j - 318)
      else frG c.R st.data.dmem j := ⟨_, rfl⟩
  obtain ⟨g, hg'⟩ : ∃ g, g = baseGhosts c (itOf c) f0 := ⟨_, rfl⟩
  have hg : BaseG c (itOf c) g := hg' ▸ baseG_baseGhosts c _ _
  have hfr : ∀ q ∈ frT, g q.2.2 = BitVec.ofNat 64 (wordOf st.data.dmem (c.R + BitVec.ofNat 64 q.1) q.2.1) := fun q hq ↦ by
    have h200 : ∀ q ∈ frT, 200 ≤ q.2.2 ∧ q.2.2 ≠ 219 ∧ q.2.2 ≠ 220 ∧ q.2.2 < 319 := by decide
    obtain ⟨a1, a2, a3, a4⟩ := h200 q hq
    have e : g q.2.2 = f0 q.2.2 := by
      rw [hg']
      unfold baseGhosts
      repeat rw [ite_eq_right (by omega)]
    rw [e, hf0']
    dsimp only
    rw [ite_eq_right a2, ite_eq_right a3, ite_eq_right (by omega), frG_eq q hq]
  have hw : ∀ {o r v : Nat}, (o, 8, r) ∈ frT → WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 v → g r = BitVec.ofNat 64 v :=
    fun hq hv ↦ (hfr _ hq).trans (by rw [hv.2])
  have h219 : g 219 = BitVec.ofNat 64 p.stream := by rw [hg', hf0']; rfl
  have h220 : g 220 = BitVec.ofNat 64 k := by rw [hg', hf0']; rfl
  have hR : chk.regions g = baseRegions c :=
    (hg.regions 1123 _ _ [] [] [] [] _ 0 [] [] []).trans (List.append_nil _)
  have hb0 : (chk.envAt c.k g st.data).base 0 = c.R - 8#64 := Env.base_eq (n := 2456) (by
    show (chk.regions g)[0]? = _
    rw [hR]; rfl)
  have hb4 : (chk.envAt c.k g st.data).regions[4]? = some (c.ra, 288) := by
    show (chk.regions g)[4]? = _
    rw [hR]; rfl
  have hst := h.base.sofar.rtPre.1
  have h205 : (g 205).toNat % 256 = f := by
    have := hfr (7, 1, 205) (by decide)
    have hf : wordOf st.data.dmem (c.R + BitVec.ofNat 64 7) 1 = f := hf.2
    have hlt : f < 256 ^ 1 := hf ▸ wordOf_lt_pow _ _ 1
    rw [show g 205 = _ from this, hf, BitVec.toNat_ofNat]
    omega
  have h206 : ∀ b : BitVec 64, WordAt st.data.dmem (c.R + 48#64) 8 b.toNat → g 206 = b := fun b hb ↦
    (hw (o := 48) (by decide) hb).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hG : ChkG c p n fb g := ⟨hg, hw (o := 128) (by decide) h.stop, hw (o := 72) (by decide) h.segs,
    hw (o := 112) (by decide) h.nWord, hw (o := 480) (by decide) h.n6, hw (o := 256) (by decide) h.reach, h219,
    fun e ↦ (hf0 (h205.symm.trans e)).imp fun b hb ↦ ⟨hb.1, h206 _ hb.2⟩, fun e ↦ hf1 fun h ↦ e (h205.trans h)⟩
  refine ⟨hc, hd, ha, fb, g, at2_of_base h.base hL hg hs (C := chk) (regs := kR) (words := chkW ++ [nW]) (rs := [])
      (al := [])
    (ro := []) (born := []) (vregs := [(.mm0, [.var 200, .var 319, .var 320, .var 321, .var 322, .var 323, .var 324,
        .var 325])])
    (ret := 0) (labs := []) (bnds := []) (dty := []) rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun q hq ↦ ?_) (fun w
        hw' j hj ↦ ?_)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun q hq ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun r b n hr h ↦ ?_)
    ⟨hG, h220, h.base.df, bl, σ, tb, ⟨h.base.sofar, h.ownApart, h.site, going_of_pre h.pre⟩, hP, hA⟩⟩
  · -- the registers
    simp only [kR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h.r12.trans h219.symm
    · exact h.r13.trans ((eval_ptr hb4 0).trans (BitVec.add_zero _)).symm
    · exact h.r14.trans h220.symm
  · -- the frame's words
    rw [chkW_eq] at hw'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw'
    obtain ⟨a1, a2, a3⟩ := frT_in q hq
    have hm : WordAt st.data.dmem (c.R + BitVec.ofNat 64 q.1) q.2.1 (wordOf st.data.dmem (c.R + BitVec.ofNat 64 q.1)
        q.2.1) :=
      ⟨Nums.mapped_R (Nums.of_stackOk hst) hst a2 a1, rfl⟩
    have hlt : wordOf st.data.dmem (c.R + BitVec.ofNat 64 q.1) q.2.1 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (wordOf_lt_pow _ _ _) (Nat.le_trans (Nat.pow_le_pow_right (by decide) a3) (by decide))
    show st.data.dmem.get? ((chk.envAt c.k g st.data).base 0 + BitVec.ofNat 64 (q.1 + 8 + j)) = some (Sym.byteOf (g q.2.2) j)
    rw [hb0, show q.1 + 8 + j = 8 + (q.1 + j) by omega, BitVec.ofNat_add 8, ← BitVec.add_assoc, BitVec.sub_add_cancel,
      BitVec.ofNat_add, ← BitVec.add_assoc, get?_of_wordAt hm hj, byteOf_eq', hfr q hq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt]
  · -- ZMM0
    obtain rfl := List.mem_singleton.mp hq
    intro j hj
    have h8 : j < 8 := by
      have hj : 64 * j < 512 := hj
      omega
    match j, h8 with
    | 0, _ => exact h.xmm0.trans hG.g200.symm
    | j + 1, h8 =>
      have hv : ∀ j < 7, g (319 + j) = lane64 (st.data.zmms.get512 .mm0) (j + 1) := fun j hj ↦ by
        have e : g (319 + j) = f0 (319 + j) := by
          rw [hg']
          unfold baseGhosts
          repeat rw [ite_eq_right (by omega)]
        rw [e, hf0']
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 319 + j - 318 = j + 1 by omega]
      have hl : ∀ j < 7, (vlaneAt [.var 200, .var 319, .var 320, .var 321, .var 322, .var 323, .var 324, .var 325] (j + 1)) =
          .var (319 + j) := by decide
      rw [hl j (by omega)]
      exact (hv j (by omega)).symm
  · rw [show chk.regions g = _ from hR, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
    cases h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
