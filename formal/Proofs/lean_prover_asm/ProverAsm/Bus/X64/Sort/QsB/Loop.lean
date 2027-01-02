module

public import ProverAsm.Bus.X64.Sort.QsB.Parts
public meta import ProverAsm.Bus.X64.Sort.QsB.Pivot
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`: its loop

`turn`: with the limit `e`, from the loop's head (45) to the epilogue (689), the words sorted, by induction on `e`. After the partition by keys below the pivot's, `quicksort` itself sorts the right part with the pivot as the ancestor's, and the loop goes on with the left one.
After the partition by keys not above the pivot's, the left part has one key, and the loop goes on with the right one. Fewer than 33 words go to the small sort, and with the limit `0` `drift::sort` sorts.
-/

namespace ProverAsm.Bus.X64.Sort.QsB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB ProverAsm.Bus.X64.Sort.Med3B
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

@[expose] public section

/-- What the loop needs of the code, the stack and the callees. -/
structure QE [Host] (rt : Runtime) (k k8 S Sc : Nat) (Z : Ctx) (R : BitVec 64) (m : MachineData) (L : Nat) : Prop where
  hp : Placed code k
  hp8 : Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure02.code k8
  hb : Body rt S 96 Z R m
  hF : QF Z
  hrq : (Z.requ 104).requ 16 = Z
  hcp : MemcpySpec rt Sc
  hm : MedAt rt Sc (8 ^ 2)
  hd : DrAt rt Sc true
  hq : 0 < L → QsAt rt Sc 256 (L - 1)
  hS : Sc + 96 ≤ S
  hS8 : 168 ≤ S
  hL : L ≤ 16

/-- **The end**: at the epilogue, the part sorted. -/
def EndC [Host] (k : Nat) (Z : Ctx) (K : BitVec 64 → BitVec 64) (m : MachineData) (B : Abs) (p l : Nat) (Q : MachineState → Prop) : Prop :=
  ∀ D st', Rel Z D m st'.data → st'.pc = Host.addrOf (k + 689) → Ch Z B D p l → Srt K (seg D.M .v p l) → D.r .rsp = B.r .rsp → Eventually (step1 Host.exe) Q st'

/-- **The loop, for the limit `e`.** -/
def Turn [Host] (k : Nat) (Z : Ctx) (m : MachineData) (e : Nat) : Prop :=
  ∀ (K : BitVec 64 → BitVec 64) (B : Abs) (p l : Nat) (st : MachineState) (Q : MachineState → Prop), LS Z K B p l e → Rel Z B m st.data → st.pc = Host.addrOf (k + 45) → EndC k Z K m B p l Q → Eventually (step1 Host.exe) Q st

end

public section

sym_walk w251 := run code jumpTargets [269, 724] 251 (S0 rsQ)
sym_walk w264 := run code jumpTargets [17, 45] 264 (S0 [])
sym_walk w427 := run code jumpTargets [17, 45, 730] 427 (S0 rsQ)

variable [Host] {rt : Runtime} {k k8 S Sc : Nat} {Z : Ctx} {K : BitVec 64 → BitVec 64} {A B C D U W : Abs} {m : MachineData} {R : BitVec 64} {p l e j L : Nat} {P0 : BitVec 64} {Q : MachineState → Prop} {q : BitVec 64 → Bool} {a : Nat}

omit [Host] in
theorem PR.ch (h : PR Z B U p l a q) : Ch Z B U p l := ⟨h.perm, fun x i1 i2 i3 i4 _ ↦ h.others x (i4 0 (by decide)) i1 i2 i3⟩

omit [Host] in
/-- A word of the left part is one of the words, with `q`. -/
theorem PR.memL (h : PR Z B U p l a q) {x : BitVec 64} (hx : x ∈ seg U.M .v p a) : x ∈ seg B.M .v p l ∧ q x = true := by rw [h.left] at hx; exact List.mem_filter.mp hx
omit [Host] in
theorem PR.memR (h : PR Z B U p l a q) {x : BitVec 64} (hx : x ∈ seg U.M .v (p + a) (l - a)) : x ∈ seg B.M .v p l ∧ q x = false := by
  rw [h.right] at hx; have := List.mem_filter.mp hx; exact ⟨this.1, by simpa using this.2⟩

omit [Host] in
theorem mem_seg {M : Loc → BitVec 64} {i : Nat} (hi : i < l) : M (.v (p + i)) ∈ seg M .v p l := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
omit [Host] in
theorem of_seg {M : Loc → BitVec 64} {x : BitVec 64} (hx : x ∈ seg M .v p l) : ∃ i < l, M (.v (p + i)) = x := by obtain ⟨i, hi, e⟩ := List.mem_map.mp hx; exact ⟨i, List.mem_range.mp hi, e⟩

/-- A state with a pivot goes on as it is. -/
theorem PV.toLS (h : PV Z K B p l e j P0) : B.r .rbp = BitVec.ofNat 64 e → LS Z K B p l e := fun hr ↦ ⟨h.l33, h.ln, h.hN, h.hNB, h.hP, h.hK, h.hst, h.hg, h.rsp, h.rbx, h.r12, h.r13, hr, h.f8, h.anc⟩

set_option maxHeartbeats 2000000 in
/-- **No key is below the pivot's** (269). -/
theorem turn_le (E : QE rt k k8 S Sc Z R m L) (ih : Turn k Z m e) (h : PV Z K B p l e j P0) (hmin : ∀ i < l, (K P0).toNat ≤ (K (B.M (.v (p + i)))).toNat) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Host.addrOf (k + 269))
    (cont : EndC k Z K m B p l Q) : Eventually (step1 Host.exe) Q st := by
  have hN := h.hN; have hNB := h.hNB; have l33 := h.l33; have ln := h.ln
  have hY := E.hb.base.ok
  have min' : ∀ x ∈ seg B.M .v p l, (K P0).toNat ≤ (K x).toNat := fun x hx ↦ by obtain ⟨i, hi, e⟩ := of_seg hx; rw [← e]; exact hmin i hi
  refine le_part E.hp E.hb E.hF E.hcp E.hS h hR hpc (fun U st1 pr usp hR1 hpc1 ↦ ?_) fun U st1 a al pr u15 u14 u8 ubp ur hR1 hpc1 ↦ ?_
  · -- every key is the pivot's
    refine cont U st1 hR1 hpc1 pr.ch ?_ usp
    have hs : Stb K (seg U.M .v p l) := by rw [pr.left]; exact h.hst.filter _
    refine srt_eq hs fun x hx y hy ↦ ?_
    obtain ⟨x1, x2⟩ := pr.memL hx
    obtain ⟨y1, y2⟩ := pr.memL hy
    have := min' x x1; have := min' y y1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at x2 y2
    omega
  · have usp := ur .rsp (by simp); have ubx := ur .rbx (by simp); have u12 := ur .r12 (by simp); have u13 := ur .r13 (by simp)
    have hr : Stb K (seg U.M .v (p + a) (l - a)) := by rw [pr.right]; exact h.hst.filter _
    have uP : ∀ i < l - a, U.M (.v (p + a + i)) ∈ Z.P := fun i hi ↦ by
      obtain ⟨x1, -⟩ := pr.memR (mem_seg (M := U.M) (p := p + a) hi)
      obtain ⟨t, ht, e⟩ := of_seg x1
      rw [← e]; exact h.hP t ht
    have uo : ∀ x, x ≠ .f 0 → Z.OkR x 1 → (∀ i, x ≠ .v i) → (∀ i, x ≠ .b i) → U.M x = B.M x := fun x h1 h2 h3 h4 ↦ pr.others x h1 h2 (fun t _ ↦ h3 _) h4
    have hleft : ∀ D : Abs, (∀ i < a, D.M (.v (p + i)) = U.M (.v (p + i))) → Srt K (seg D.M .v p a) := fun D hD ↦ by
      rw [seg_congr hD]
      refine srt_eq (by rw [pr.left]; exact h.hst.filter _) fun x hx y hy ↦ ?_
      obtain ⟨x1, x2⟩ := pr.memL hx
      obtain ⟨y1, y2⟩ := pr.memL hy
      have := min' x x1; have := min' y y1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at x2 y2
      omega
    -- the right part sorted: done
    have fin : ∀ C : Abs, (∀ x, x ≠ .f 24 → C.M x = U.M x) → C.r .rsp = U.r .rsp → EndC k Z K m C (p + a) (l - a) Q := fun C cM csp D st' hR2 hpc2 ch srt dsp ↦ by
      have cv : ∀ i, C.M (.v i) = U.M (.v i) := fun i ↦ cM _ (by simp)
      have c0 : Ch Z U C p l := ⟨by rw [seg_congr fun i _ ↦ cv _], fun x _ _ _ i4 _ ↦ cM x (i4 _ (by decide))⟩
      have dl : ∀ i < a, D.M (.v (p + i)) = U.M (.v (p + i)) := fun i hi ↦ (ch.others _ (show p + i + 1 ≤ Z.N by omega) (fun t ht ↦ by simp only [ne_eq, Loc.v.injEq]; omega) (by simp) (by simp) (by simp)).trans (cv _)
      refine cont D st' hR2 hpc2 ((pr.ch.trans c0).trans (ch.sub (by omega) (by omega) hN)) (srt_parts (hleft D dl) srt (by omega) fun x hx y hy ↦ ?_) (dsp.trans (csp.trans usp))
      rw [seg_congr dl] at hx
      have hy := ch.perm.subset hy
      rw [seg_congr fun i _ ↦ cv _] at hy
      obtain ⟨x1, x2⟩ := pr.memL hx
      obtain ⟨y1, y2⟩ := pr.memR hy
      simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq] at x2 y2
      omega
    refine go (ri := 0) (A := U.ret (k + 0)) (ls := [.f 0, .f4 16, .f 24]) E.hp w427 (by decide +kernel) hY rfl (hR1.ret _) hpc1 (rsQ_ok E.hF) rsQ_ap (rsQ_al (A := U.ret (k + 0)) (usp.trans h.rsp)) ?_
    refine ⟨?_, ?_, ?_, trivial⟩
    all_goals
      intro st2 hR2 hc2 hs2
      cells [Abs.ret, u13, h.r13, u15, u14, BitVec.toNat_ofNat] at hc2
      generalize hC : Cells.next _ _ _ = C at hR2
    all_goals trace_state
    all_goals sorry

end

end ProverAsm.Bus.X64.Sort.QsB
