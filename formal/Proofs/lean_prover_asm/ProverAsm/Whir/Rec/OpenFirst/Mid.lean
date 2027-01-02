module

public import ProverAsm.Whir.Rec.Kit.WideWalk
public import ProverAsm.Whir.Rec.Kit.Objects
public import ProverX64V3Clmul.Whir.Open.Nums
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Whir.Rec.Rounds.FreeWalk
import ProverAsm.Heavy

/-!
# The openings of level 0: walks inside a loop

A loop of the body keeps most of the frame and the blocks that it reads. `MidF` says so of the state `mA` at the loop's start: the frame is the same outside the ranges `L`, and the blocks `R` are the same. So
what the loop reads is said once, of `mA`.

- `mg`: the ghosts of a walk's template: a register from `18` on, a word of a region from `40` on, a region's address from `60` on, and `1000 + o` for the word `o` of the frame at `mA`.
- `mid_walk`, `mid_leaf`: a walk, and what stays at its leaf.
- `part_ok`, `parts_apart`: a part of a held block as a region.
- `has_grow`: the numbers in a buffer after a step that appends some.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.Open (Has)
open ProverAsm.Whir.Rec.Rounds (aligned_of)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The word `o` of the frame at `mA`. -/
def fv (m0 mA : MachineData) (o : Nat) : Nat := wordOf mA.dmem (fr m0 o) 8

def mg (m0 mA : MachineData) (es : List (BitVec 64 × Nat)) (rs ws : List (BitVec 64)) (j : Nat) : BitVec 64 :=
  if 1000 ≤ j then BitVec.ofNat 64 (fv m0 mA (j - 1000)) else if j = 17 then rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  else if 60 ≤ j then (es.map (·.1)).getD (j - 60) 0 else if 40 ≤ j then ws.getD (j - 40) 0 else rs.getD (j - 18) 0

/-- **What a state inside a loop keeps** of the loop's start `mA`. -/
structure MidF [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (mA : MachineData) (L : List (Nat × Nat)) (R : List (BitVec 64 × Nat)) (f : Nat) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m
  frame : FrSame m0 recFrame (recFrame + 8 + 8) L mA.dmem m.dmem
  same : OwnSame R mA.dmem m.dmem

/-- The ranges `L` lie in those of `L'`. -/
def within (L L' : List (Nat × Nat)) : Bool := L.all fun r ↦ Nat.ble r.2 r.1 || L'.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mA m : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {f f' k : Nat} {A : Cut2} {s0 st st' : MachineState}
  {es : List (BitVec 64 × Nat)} {rs ws : List (BitVec 64)}

theorem MidF.start (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own mA) : MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R f mA :=
  ⟨h, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- A part of a held block. -/
theorem part_ok (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) {b : BitVec 64 × Nat} (hb : b ∈ own) {o n : Nat} (hn : o + n ≤ b.2) (h0 : 0 < n) :
    Mapped m.dmem (b.1 + BitVec.ofNat 64 o) n ∧ NoWrap (b.1 + BitVec.ofNat 64 o) n ∧ (b.1 + BitVec.ofNat 64 o).toNat = b.1.toNat + o ∧ b.1.toNat + b.2 ≤ 2 ^ 64 ∧
      ∀ q, InRange (b.1 + BitVec.ofNat 64 o) n q → InRange b.1 b.2 q := by
  have hl := h.la.2.2 _ (h.own.live _ hb)
  have hw : b.1.toNat + b.2 ≤ 2 ^ 64 := hl.2.1
  have e : (b.1 + BitVec.ofNat 64 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hnw : NoWrap (b.1 + BitVec.ofNat 64 o) n := by unfold NoWrap; rw [e]; omega
  have hin : ∀ q, InRange (b.1 + BitVec.ofNat 64 o) n q → InRange b.1 b.2 q := fun q hq ↦ by
    rw [inRange_iff hnw, e] at hq
    exact (inRange_iff hw).mpr (by omega)
  exact ⟨fun i hi ↦ (live_byte h.la (h.own.live _ hb) (hin _ (inRange_lt' hi))).1, hnw, e, hw, hin⟩

/-- Regions that are parts of held blocks. -/
theorem extra_of (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m)
    (hp : ∀ r ∈ es, 0 < r.2 ∧ ∃ b ∈ own, ∃ o, r.1 = b.1 + BitVec.ofNat 64 o ∧ o + r.2 ≤ b.2) (ha : es.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) : Extra S m0 m es where
  map r hr := by
    obtain ⟨h0, b, hb, o, e, hn⟩ := hp r hr
    have := part_ok h hb hn h0
    rw [e]
    exact ⟨this.1, this.2.1, h0⟩
  stk r hr q hq := by
    obtain ⟨h0, b, hb, o, e, hn⟩ := hp r hr
    rw [e] at hq
    exact h.own_stk H hb ((part_ok h hb hn h0).2.2.2.2 q hq)
  apart := ha

/-- Parts of two held blocks are apart. -/
theorem parts_apart (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) {b b' : BitVec 64 × Nat} (hb : b ∈ own) (hb' : b' ∈ own) (hne : b ≠ b') {o n o' n' : Nat} (hn : o + n ≤ b.2)
    (hn' : o' + n' ≤ b'.2) (h0 : 0 < n) (h0' : 0 < n') : Apart (b.1 + BitVec.ofNat 64 o) n (b'.1 + BitVec.ofNat 64 o') n' := by
  have p := part_ok h hb hn h0
  have p' := part_ok h hb' hn' h0'
  exact Fragment.apart_of_disjoint h0 h0' p.2.1 p'.2.1 fun q h1 h2 ↦ hne (live_eq h.la (h.own.live _ hb) (h.own.live _ hb') (p.2.2.2.2 q h1) (p'.2.2.2.2 q h2))

/-- A word of the frame that the loop does not write. -/
theorem MidF.word (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R f m) (hS : recFrame + 8 ≤ S) {o : Nat} (hc : clear L o = true)
    (ho : o + 8 ≤ recFrame) : FrWord m0 o (fv m0 mA o) m := by
  have h1 := H.rsp
  have e := Eqs.ofFrame h.frame hc (by omega)
  refine ⟨fun i hi ↦ ?_, e.word⟩
  have e1 : slot m0 recFrame o + BitVec.ofNat 64 i = slot m0 recFrame (o + i) := by unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e2 : (slot m0 recFrame (o + i)).toNat = (rspOf m0).toNat - recFrame + (o + i) := by
    unfold slot
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
  refine h.kept.stk_map H (H.stkR.mpr ?_)
  rw [show fr m0 o + BitVec.ofNat 64 i = slot m0 recFrame (o + i) from e1, e2]
  omega

theorem fv_lt (o : Nat) : fv m0 mA o < 2 ^ 64 := ProverX64V3Clmul.Whir.Open.word_lt _ _

/-- The numbers of a block that the loop does not write. -/
theorem MidF.has (h : MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R f m) {p : BitVec 64} {n c : Nat} (hb : (p, c) ∈ R) (hn : 8 * n ≤ c) {F : Nat → Nat} (hh : Has n F p mA) : Has n F p m :=
  hh.same fun i hi ↦ Eqs.ofOwn h.same (p := p) (n := 8 * n) (.inr ⟨_, hb, rfl, hn⟩) i hi

/-- **A walk inside a loop.** `us` are the words of the frame that its template takes from `mA`. -/
theorem mid_walk (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R recFrame st.data) (hS : recFrame + 8 ≤ S) {code : List Directive}
    (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hA : WideAt m0 recFrame es A (mg m0 mA es rs ws)) (hE : Extra S m0 st.data es)
    (hpc : st.pc = Host.addrOf (k + A.i)) {rgs : List (Reg64 × NativeRustcX64.Sym)} {us os : List Nat} {wds : List Write} (hrg : A.regs = (.rsp, .ptr 0 (8 : Nat)) :: rgs)
    (hwd : A.words = (us.map fun o ↦ fw o (.var (1000 + o))) ++ wds) (hus : (us.all fun o ↦ clear L o && Nat.ble (o + 8) 7816) = true) (hbd : A.bounds = os.map fun o ↦ alignFactAt 0 (o + 8) 16)
    (hos : ∀ o ∈ os, o % 16 = 0 ∧ o < recFrame) (hlb : A.labels = []) (hregs : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (A.envAt k (mg m0 mA es rs ws) st.data)) rgs)
    (hwds : AllOf (fun w ↦ w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k (mg m0 mA es rs ws) st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k (mg m0 mA es rs ws) st.data)).toNat) wds)
    (hal : AllOf (fun p ↦ p.1.eval (A.envAt k (mg m0 mA es rs ws) st.data) = (A.envAt k (mg m0 mA es rs ws) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : AllOf (fun p ↦ VecOk (A.envAt k (mg m0 mA es rs ws) st.data) p.2 (st.data.zmms.get512 p.1)) A.vregs)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (mg m0 mA es rs ws) st.data) k) lv) (hr : Reaches s0 st) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k (mg m0 mA es rs ws) st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st := by
  have hfr : recFrame = 7816 := rfl
  refine wide_walk H h.kept hS hp hw hA hE hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ absurd (hlb ▸ hp') List.not_mem_nil) (fun p hp' ↦ mem_of_allOf hal hp') (fun p hp' ↦ mem_of_allOf hv hp')
    (aligned_of os hbd hos H (by omega) hA) hret hr cont
  · rw [hrg] at hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · refine h.kept.rsp.trans ((wide_ptr hA 0).trans ?_).symm
      simp [slot]
    · exact mem_of_allOf hregs hp'
  · rw [hwd] at hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hw'
      have := List.all_eq_true.mp hus o ho
      simp only [Bool.and_eq_true, Nat.ble_eq] at this
      refine ⟨rfl, ?_⟩
      have hx := h.word H hS this.1 (by omega)
      rw [show (A.envAt k (mg m0 mA es rs ws) st.data).base (fw o (.var (1000 + o))).r = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) from wide_base hA]
      rw [show (fw o (.var (1000 + o))).off = o + 8 from rfl, base_slot]
      have e : (NativeRustcX64.Sym.eval (A.envAt k (mg m0 mA es rs ws) st.data) (fw o (.var (1000 + o))).v).toNat = fv m0 mA o := by
        show (mg m0 mA es rs ws (1000 + o)).toNat = _
        unfold mg
        rw [ite_eq_left (Nat.le_add_right 1000 o), Nat.add_sub_cancel_left, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (fv_lt o)
      rw [e]
      exact hx
    · exact mem_of_allOf hwds hw'

/-- **What stays at a leaf of such a walk.** A range that it writes is in the frame, in the ranges `L`, or in a part of a held block that is none of `R`. -/
theorem mid_leaf (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8)
    (h : MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R recFrame st.data) (hS : recFrame + 8 ≤ S) (hA : WideAt m0 recFrame es A (mg m0 mA es rs ws)) (hE : Extra S m0 st.data es)
    (hR : ∀ b ∈ R, b = (ps, proverStateBytes) ∨ b ∈ own) {lf : Leaf} (hl : lf.Holds (A.envAt k (mg m0 mA es rs ws) st.data) k st') {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int)))
    (ho : o + f' = recFrame + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true) (hL : within (frOf lim) L = true)
    (hlim : AllOf (fun p ↦ (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨ ∃ i r, p.1 = i + 1 ∧ es[i]? = some r ∧ p.2.2 ≤ r.2 ∧ ∃ b ∈ own, b ∉ R ∧ ∀ q, InRange r.1 r.2 q → InRange b.1 b.2 q) lim) :
    MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R f' st'.data ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, ∀ i r, p.1 = i + 1 → es[i]? = some r → ¬ (r.1.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < r.1.toNat + p.2.2)) → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨h1, h2, h3⟩ := wide_leaf (f' := f') H hAr h.kept (by omega) hS hA hE hl hsp ho hw fun p hp ↦ (mem_of_allOf hlim hp).imp_right fun ⟨i, r, e1, e2, e3, b, hb, _, hin⟩ ↦
    ⟨i, r, e1, e2, e3, fun q hq ↦ .inr ⟨b, hb, hin q hq⟩⟩
  refine ⟨⟨h1, (h.frame.trans h2).mono ?_, h.same.trans fun b hb q hq ↦ ?_⟩, h3⟩
  · refine List.all_eq_true.mpr fun r hr ↦ ?_
    rcases List.mem_append.mp hr with hr | hr
    · refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, hr, ?_⟩))
      simp
    · exact List.all_eq_true.mp hL r hr
  · have hoff : ¬ scratchRet m0 S q := (hR b hb).elim (fun e hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, e ▸ hq⟩) fun hx ↦ h.kept.own_stk H hx hq
    refine h3 q hoff fun p hp i r e1 e2 hx ↦ ?_
    rcases mem_of_allOf hlim hp with ⟨h0, -⟩ | ⟨i', r', e1', e2', e3, b', hb', hn, hin⟩
    · omega
    · obtain rfl : i = i' := by omega
      rw [e2] at e2'
      cases e2'
      have hq' := hin q ((inRange_iff (hE.map r (List.mem_of_getElem? e2)).2.1).mpr (by omega))
      rcases hR b hb with e | hb
      · subst e
        exact h.kept.own_ps H hb' hq' hq
      · exact hn (live_eq h.kept.la (h.kept.own.live _ hb) (h.kept.own.live _ hb') hq hq' ▸ ‹b ∈ R›)

end

/-- **The numbers of a buffer after a step that appends `c` more.** -/
theorem has_grow {d d' : MachineData} {p : BitVec 64} {n c : Nat} {F : Nat → Nat} (h : Has n F p d) (hs : ∀ i < 8 * n, d'.dmem.get? (p + BitVec.ofNat 64 i) = d.dmem.get? (p + BitVec.ofNat 64 i))
    (hv : ∀ j < c, wordOf d'.dmem (p + BitVec.ofNat 64 (8 * (n + j))) 8 = F (n + j)) : Has (n + c) F p d' := fun j hj ↦ by
  by_cases hx : j < n
  · exact h.same hs j hx
  · have := hv (j - n) (by omega)
    rwa [show n + (j - n) = j by omega] at this

end

end ProverAsm.Whir.Rec.OpenFirst
