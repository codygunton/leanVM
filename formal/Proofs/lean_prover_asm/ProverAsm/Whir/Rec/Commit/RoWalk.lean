module

public import ProverAsm.Whir.Rec.Kit.FrameWalk
import ProverAsm.Heavy

/-!
# Walks that also read words outside the frame

As `Kit/FrameWalk.lean`, for a template with more regions after the frame, which the walk only reads: a GOT slot, `TOPOLOGY`, a word of the configuration, a word of a held block (`Reads`).

- `ro_walk`: the walk, from the values of its registers, words, labels and aliases.
- `ro_leaf`: what the cut keeps at a leaf. `ro_reg`, `ro_fr`: a register and a word of the frame there.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit

set_option linter.unusedSectionVars false

@[expose] public section

/-- A region that a walk reads beside the frame: data memory, not empty, off the stack and the `n` bytes of arguments. -/
structure ReadOk (S n : Nat) (m0 : MachineData) (d : DataMem) (r : BitVec 64 × Nat) : Prop where
  pos : 0 < r.2
  wrap : NoWrap r.1 r.2
  map : Mapped d r.1 r.2
  off : ∀ q, InRange r.1 r.2 q → ¬ scratchRet m0 S q ∧ ¬ InRange (off (rspOf m0) 8) n q

/-- **The template's regions are the frame and then `ro`.** -/
structure Reads (A : Cut2) (F n : Nat) (S : Nat) (m0 : MachineData) (d : DataMem) (g : Nat → BitVec 64) (ro : List (BitVec 64 × Nat)) : Prop where
  rs : A.regions g = (rspOf m0 - BitVec.ofNat 64 (F + 8), F + 16 + n) :: ro
  ok : ∀ r ∈ ro, ReadOk S n m0 d r
  apart : ro.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  al : F % 16 = 8

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f f' F n : Nat} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st st' : MachineState}
  {ro : List (BitVec 64 × Nat)}

theorem Reads.base (hA : Reads A F n S m0 st.data.dmem g ro) : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 (F + 8), F + 16 + n) := by
  show (A.regions g)[0]? = _
  rw [hA.rs]
  rfl

theorem Reads.ptr (hA : Reads A F n S m0 st.data.dmem g ro) (o : Nat) : (A.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8) = slot m0 F o := by
  have h := ptr_slot (m0 := m0) (F := F) (n := n) (k := k) (A := { i := 0, rs := [(17, F + 16 + n)], regs := [], words := [] }) (g := fun _ ↦ rspOf m0 - BitVec.ofNat 64 (F + 8))
    ⟨rfl, rfl, hA.al, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, fun _ h ↦ absurd h List.not_mem_nil⟩ rfl (d := st.data) o
  rw [← h]
  show _ = _ + BitVec.ofInt 64 ((o + 8 : Nat) : Int)
  rw [BitVec.ofInt_natCast]
  congr 1
  show (((A.envAt k g st.data).regions[0]?).map (·.1)).getD 0 = _
  rw [hA.base (k := k)]
  rfl

/-- A pointer into the frame. -/
theorem Reads.eval_ptr (hA : Reads A F n S m0 st.data.dmem g ro) (o : Nat) : (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (A.envAt k g st.data) = slot m0 F o := by
  rw [← hA.ptr (k := k) o]
  show _ + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [BitVec.ofInt_natCast]

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n)
include H hAr

theorem Reads.wf (hA : Reads A F n S m0 st.data.dmem g ro) (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own st.data) (hS : F + 8 ≤ S) : (A.envAt k g st.data).WFRo := by
  have h1 := H.rsp
  have h2 := hAr.wrap
  have h3 := H.sub hS
  have hw := frame_wf (k := 0) H hAr h hS (A := { i := 0, rs := [(17, F + 16 + n)], regs := [], words := [] }) (g := fun _ ↦ rspOf m0 - BitVec.ofNat 64 (F + 8))
    ⟨rfl, rfl, hA.al, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, fun _ h ↦ absurd h List.not_mem_nil⟩ rfl
  have hm : Mapped st.data.dmem (rspOf m0 - BitVec.ofNat 64 (F + 8)) (F + 16 + n) := hw.mapped 0 _ _ rfl
  have hn : NoWrap (rspOf m0 - BitVec.ofNat 64 (F + 8)) (F + 16 + n) := hw.noWrap 0 _ _ rfl
  have hf : ∀ r ∈ ro, Apart (rspOf m0 - BitVec.ofNat 64 (F + 8)) (F + 16 + n) r.1 r.2 := fun r hr ↦ by
    obtain ⟨p0, p1, -, p3⟩ := hA.ok r hr
    refine Fragment.apart_of_disjoint (by omega) p0 hn p1 fun q hq hq' ↦ ?_
    obtain ⟨a1, a2⟩ := p3 q hq'
    rw [inRange_iff hn, h3] at hq
    by_cases hc : q.toNat < (rspOf m0).toNat + 8
    · exact a1 (H.stkR.mpr (by omega))
    · have e1 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
      exact a2 ((inRange_iff (by rw [e1]; omega)).mpr (by rw [e1]; omega))
  refine wf_of (fun r hr ↦ ?_) ?_
  · rw [hA.rs] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hm, hn⟩
    · exact ⟨(hA.ok r hr).map, (hA.ok r hr).wrap⟩
  · rw [hA.rs]
    exact List.pairwise_cons.mpr ⟨hf, hA.apart⟩

/-- **A walk that writes the frame and reads `ro`.** `hro`: its words outside the frame. -/
theorem ro_walk (hA : Reads A F n S m0 st.data.dmem g ro) (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own st.data) (hS : F + 8 ≤ S) {code : List Directive} (hp : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hpc : st.pc = Host.addrOf (k + A.i))
    (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, w.r = 0 → w.n = 8 ∧ 8 ≤ w.off ∧ WordAt st.data.dmem (slot m0 F (w.off - 8)) 8 (w.v.eval (A.envAt k g st.data)).toNat)
    (hro : ∀ w ∈ A.words, w.r ≠ 0 → ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i))
    (hl : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (ha : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) (hv : A.vregs = []) (hb : A.bounds = [])
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine walk_step hp hw hpc (hA.wf H hAr h hS) (Cut2.match_of hregs (fun w hw i hi ↦ ?_) hl ha (fun p hp ↦ ?_) fun p hp ↦ ?_) hret hr cont
  · by_cases h0 : w.r = 0
    · obtain ⟨h1, h2, h3⟩ := hwords w hw h0
      have hx := known_word h3 (i := i) (by omega)
      have e : (A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i) = slot m0 F (w.off - 8) + BitVec.ofNat 64 i := by
        rw [h0, ← hA.ptr (k := k), Nat.sub_add_cancel h2, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (congrArg _ e).trans hx
    · exact hro w hw h0 i hi
  · rw [hv] at hp
    cases hp
  · rw [hb] at hp
    cases hp

/-- **What a cut keeps at a leaf of such a walk.** -/
theorem ro_leaf (hA : Reads A F n S m0 st.data.dmem g ro) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own st.data) (hF : 48 ≤ F) (hS : F + 8 ≤ S)
    {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = F + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : frameLim F lim = true) :
    CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ' lines' own st'.data ∧ FrSame m0 F (F + 8 + n) (frOf lim) st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hl' := List.all_eq_true.mp hlim
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hl'
  have hb := hA.base (k := k)
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 f' := by
    have h0 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) := hl.1.regs .rsp _ hsp
    have h1 : (A.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (F + 8) := by
      show (((A.envAt k g st.data).regions[0]?).map (·.1)).getD 0 = _
      rw [hb]
      rfl
    have hr := H.rsp
    rw [h0, h1, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS, H.sub (by omega)]
    omega
  obtain ⟨h1, h2, h3⟩ := leaf_keep (A := n) H hAr h hF hS (env := A.envAt k g st.data) rfl rfl (hA.wf H hAr h hS) hb hl.1 hrsp hw fun p hp ↦ .inl (hl' p hp)
  exact ⟨h1, h2, fun q hq ↦ h3 q hq fun p hp h0 ↦ absurd (hl' p hp).1 h0⟩

omit H hAr in
/-- A word of the frame at a leaf. -/
theorem ro_fr (hA : Reads A F n S m0 st.data.dmem g ro) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat} {v : Sym} (h : hasWord A lf.S 0 (o + 8) v = true) :
    WordAt st'.data.dmem (slot m0 F o) 8 (v.eval (A.envAt k g st.data)).toNat := by
  have h1 := leaf_word hl.1 h (hA.base (k := k))
  rw [← hA.ptr (k := k) o]
  have e : (A.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (F + 8) := by
    show (((A.envAt k g st.data).regions[0]?).map (·.1)).getD 0 = _
    rw [hA.base (k := k)]
    rfl
  rw [e]
  exact h1

end

end

end ProverAsm.Whir.Rec.Commit
