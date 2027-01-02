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
      have dl : ∀ i < a, D.M (.v (p + i)) = U.M (.v (p + i)) := fun i hi ↦ (ch.others (.v (p + i)) (show p + i + 1 ≤ Z.N by omega) (fun t ht ↦ by simp only [ne_eq, Loc.v.injEq]; omega) (by simp) (by simp) (by simp)).trans (cv _)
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
    · omega
    · have cM : ∀ x, x ≠ .f 24 → C.M x = U.M x := fun x hx ↦ by rw [← hC]; states; cells [Abs.ret, Nat.reduceMul, hx]
      have csp : C.r .rsp = U.r .rsp := by rw [← hC]; states; cells [Abs.ret]
      refine ih K C (p + a) (l - a) st2 Q ⟨by omega, by omega, by omega, by omega, fun i hi ↦ by rw [cM _ (by simp)]; exact uP i hi, fun x hx ↦ (cM _ (by simp)).trans ((uo (.k x) (by simp) ⟨rfl, hx⟩ (by simp) (by simp)).trans (h.hK x hx)), by rw [seg_congr fun i _ ↦ cM _ (by simp)]; exact hr,
        (cM _ (by simp)).trans ((uo .g (by simp) rfl (by simp) (by simp)).trans h.hg), csp.trans (usp.trans h.rsp), ?_, ?_, ?_, ?_, (cM _ (by simp)).trans ((uo (.f 8) (by simp) (qw_ok E.hF rfl (by decide)) (by simp) (by simp)).trans h.f8), .inl ?_⟩ hR2 hs2 (fin C cM csp)
      · rw [← hC]; states; cells [Abs.ret, ubx, h.rbx]
      · rw [← hC]; states; cells [Abs.ret, u8]
      · rw [← hC]; states; cells [Abs.ret, u14]
      · rw [← hC]; states; cells [Abs.ret, ubp]
      · rw [← hC]; states; cells [Abs.ret, Nat.reduceMul]
    · have cM : ∀ x, x ≠ .f 24 → C.M x = U.M x := fun x hx ↦ by rw [← hC]; states; cells [Abs.ret, Nat.reduceMul, hx]
      have csp : C.r .rsp = U.r .rsp := by rw [← hC]; states; cells [Abs.ret]
      refine small16 E.hp E.hp8 E.hb E.hS8 E.hF.h2 E.hF.q E.hrq (K := K) (p := p + a) (l := l - a) ⟨by omega, by omega, by omega, fun i hi ↦ by rw [cM _ (by simp)]; exact uP i hi, fun x hx ↦ (cM _ (by simp)).trans ((uo (.k x) (by simp) ⟨rfl, hx⟩ (by simp) (by simp)).trans (h.hK x hx)), by rw [seg_congr fun i _ ↦ cM _ (by simp)]; exact hr,
        csp.trans (usp.trans h.rsp), ?_, ?_, ?_, (cM _ (by simp)).trans ((uo .g (by simp) rfl (by simp) (by simp)).trans h.hg)⟩ hR2 hs2 (fin C cM csp)
      · rw [← hC]; states; cells [Abs.ret, u8]
      · rw [← hC]; states; cells [Abs.ret, u14]
      · rw [← hC]; states; cells [Abs.ret, ubx, h.rbx]

omit [Host] in
/-- The limit as an argument. -/
theorem lim_arg {x : BitVec 64} (he : e ≤ 16) (h : x = BitVec.ofNat 64 e) : uop .trunc .W32 x = BitVec.ofNat 64 e := by
  have : ∀ e < 17, uop .trunc .W32 (BitVec.ofNat 64 e) = BitVec.ofNat 64 e := by decide
  rw [h]; exact this e (by omega)

set_option maxHeartbeats 4000000 in
/-- **The partition by keys below the pivot's** (97), the two parts, or the other partition. -/
theorem turn_less (E : QE rt k k8 S Sc Z R m L) (heL : e + 1 ≤ L) (ih : Turn k Z m e) (h : PV Z K B p l e j P0) (hax : B.r .rax = P0) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Host.addrOf (k + 97))
    (cont : EndC k Z K m B p l Q) : Eventually (step1 Host.exe) Q st := by
  have hN := h.hN; have hNB := h.hNB; have l33 := h.l33; have ln := h.ln; have hL := E.hL
  have hY := E.hb.base.ok
  refine less_part E.hp E.hb E.hF E.hcp E.hS h hax hR hpc fun U st1 a pr u14 u6 ur hR1 hpc1 ↦ ?_
  have al := pr.al
  have usp := ur .rsp (by simp); have ubx := ur .rbx (by simp); have u12 := ur .r12 (by simp); have u13 := ur .r13 (by simp); have ubp := ur .rbp (by simp)
  have uo : ∀ x, x ≠ .f 0 → Z.OkR x 1 → (∀ i, x ≠ .v i) → (∀ i, x ≠ .b i) → U.M x = B.M x := fun x h1 h2 h3 h4 ↦ pr.others x h1 h2 (fun t _ ↦ h3 _) h4
  have uk : ∀ x ∈ Z.P, U.M (.k x) = K x := fun x hx ↦ (uo (.k x) (by simp) ⟨rfl, hx⟩ (by simp) (by simp)).trans (h.hK x hx)
  have ug := (uo .g (by simp) rfl (by simp) (by simp)).trans h.hg
  have uf : ∀ o, o % 8 = 0 → 0 < o → o ≤ 8 ∨ 24 ≤ o ∧ o ≤ 96 → U.M (.f o) = B.M (.f o) := fun o h1 h2 h3 ↦ uo _ (by simp only [ne_eq, Loc.f.injEq]; omega) (qw_ok E.hF h1 h3) (by simp) (by simp)
  have u16 : U.M (.f4 16) = B.M (.f4 16) := uo _ (by simp) ⟨rfl, E.hF.q.symm, by rw [E.hF.q, E.hF.F]; decide, .inr (by rw [E.hF.h2, E.hF.q]; decide)⟩ (by simp) (by simp)
  have uP : ∀ i < l, U.M (.v (p + i)) ∈ Z.P := fun i hi ↦ by
    obtain ⟨t, ht, e⟩ := of_seg (pr.perm.subset (mem_seg (M := U.M) (p := p) hi))
    rw [← e]; exact h.hP t ht
  refine go (ri := 264) (A := U.ret (k + 264)) (ls := [.f 0, .f4 16, .f 24]) E.hp w251 (by decide +kernel) hY rfl (hR1.ret _) hpc1 (rsQ_ok E.hF) rsQ_ap (rsQ_al (A := U.ret (k + 264)) (usp.trans h.rsp)) ?_
  refine ⟨?_, ?_, ?_, trivial⟩
  all_goals
    intro st2 hR2 hc2 hs2
    cells [Abs.ret, u13, h.r13, u14, BitVec.toNat_ofNat] at hc2
    generalize hC : Cells.next _ _ _ = C at hR2
  · -- no key is below the pivot's
    have a0 : a = 0 := by rw [BitVec.and_self] at hc2; have := congrArg BitVec.toNat hc2; simp only [BitVec.toNat_ofNat] at this; omega
    subst a0
    have cM : ∀ x, C.M x = U.M x := fun x ↦ by rw [← hC]; states; cells [Abs.ret]
    have hn : ∀ x ∈ seg B.M .v p l, ¬(K x).toNat < (K P0).toNat := fun x hx hlt ↦ by
      have : x ∈ seg U.M .v p 0 := by rw [pr.left]; exact List.mem_filter.mpr ⟨hx, decide_eq_true hlt⟩
      cases this
    have es : seg U.M .v p l = seg B.M .v p l := by
      have := pr.right
      rwa [Nat.add_zero, Nat.sub_zero, List.filter_eq_self.mpr fun x hx ↦ by simpa using hn x hx] at this
    have ev : ∀ i < l, U.M (.v (p + i)) = B.M (.v (p + i)) := fun i hi ↦ List.map_inj_left.mp es i (List.mem_range.mpr hi)
    have cv : ∀ i < l, C.M (.v (p + i)) = B.M (.v (p + i)) := fun i hi ↦ (cM _).trans (ev i hi)
    have pv : PV Z K C p l e j P0 := by
      refine ⟨l33, ln, hN, hNB, fun i hi ↦ by rw [cM]; exact uP i hi, fun x hx ↦ (cM _).trans (uk x hx), by rw [seg_congr cv]; exact h.hst, (cM _).trans ug, ?_, ?_, ?_, ?_, ((cM _).trans (uf 8 rfl (by decide) (by decide))).trans h.f8, ?_, h.jl, (cv _ h.jl).trans h.hj, ?_, ((cM _).trans (uf 32 rfl (by decide) (by decide))).trans h.f32, ((cM _).trans (uf 40 rfl (by decide) (by decide))).trans h.f40, by rw [cM, u16]; exact h.f16⟩
      · rw [← hC]; states; cells [Abs.ret, usp, h.rsp]
      · rw [← hC]; states; cells [Abs.ret, ubx, h.rbx]
      · rw [← hC]; states; cells [Abs.ret, u12, h.r12]
      · rw [← hC]; states; cells [Abs.ret, u13, h.r13]
      · rw [cM, uf 24 rfl (by decide) (by decide)]
        rcases h.anc with h1 | ⟨h1, h2, h3, h4, h5⟩
        · exact .inl h1
        · have ea : C.M .a = B.M .a := (cM _).trans (uo .a (by simp) ⟨rfl, h1⟩ (by simp) (by simp))
          exact .inr ⟨h1, h2, h3, by rw [ea]; exact h4, fun i hi ↦ by rw [ea, cv i hi]; exact h5 i hi⟩
      · rw [← hC]; states; cells [Abs.ret, ubp, h.rbp]
    refine turn_le E ih pv (fun i hi ↦ by rw [cv i hi]; exact Nat.le_of_not_lt (hn _ (mem_seg hi))) hR2 hs2 fun D st' hR3 hpc3 ch srt dsp ↦ ?_
    exact cont D st' hR3 hpc3 (pr.ch.trans ((⟨by rw [seg_congr fun i _ ↦ cM _], fun x _ _ _ _ _ ↦ cM x⟩ : Ch Z U C p l).trans ch)) srt (dsp.trans (by rw [← hC]; states; cells [Abs.ret, usp]))
  · omega
  · -- the right part, by `quicksort` itself
    have cM : ∀ x, x ≠ .f 0 → C.M x = U.M x := fun x hx ↦ by rw [← hC]; states; cells [Abs.ret, hx]
    have cv : ∀ i, C.M (.v i) = U.M (.v i) := fun i ↦ cM _ (by simp)
    have c40 : C.M (.f 40) = P0 := ((cM _ (by simp)).trans (uf 40 rfl (by decide) (by decide))).trans h.f40
    have ok40 : Z.OkR (.f 40) 1 := qw_ok E.hF rfl (by decide)
    have hw := hY.hw; have flo := hY.flo; have fhi := hY.fhi; have hhi := E.hb.base.hi
    rw [E.hF.F] at fhi
    have a40 : (Z.addr (.f 40)).toNat = Z.fb.toNat + 40 := by
      show (Z.fb + BitVec.ofNat 64 40).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hpj := h.hP j h.jl
    rw [h.hj] at hpj
    have right : Stb K (seg U.M .v (p + a) (l - a)) := by rw [pr.right]; exact h.hst.filter _
    refine callQ (E.hq (by omega)) E.hb E.hS (by decide) (by rw [E.hF.q]; decide) (.inr E.hF.h2) hR2 hs2.1 (by rw [← hC]; states; cells [Abs.ret, usp, h.rsp]; adz) ((cM _ (by simp)).trans ug) (K := K) (lo := p + a) (n := l - a)
      ⟨by omega, by omega, by omega, by omega, fun i hi ↦ by rw [cv, Nat.add_assoc]; exact uP _ (by omega), fun x hx ↦ (cM _ (by simp)).trans (uk x hx), by rw [seg_congr fun i _ ↦ cv _]; exact right, by rw [← hC]; states; cells [Abs.ret, u12, h.r12, u14]; adi, by rw [← hC]; states; cells [Abs.ret, u6],
        by rw [← hC]; states; cells [Abs.ret, ubx, h.rbx], by rw [← hC]; states; cells [Abs.ret, uf 8 rfl (by decide) (by decide), h.f8], ⟨e, by omega, lim_arg (by omega) (by rw [← hC]; states; cells [Abs.ret, u16, h.f16, Nat.reduceEqDiff])⟩⟩ (some (Z.addr (.f 40)))
      (fun x hx ↦ by
        cases hx
        refine ⟨.f 40, ok40, rfl, rfl, by omega, by omega, ?_, ?_⟩
        · have := hY.sv; simp only [Ctx.Off] at this; unfold Apart; omega
        · have := hY.sb; simp only [Ctx.Off] at this; unfold Apart; omega)
      (.inr ⟨.f 40, rfl, ok40, rfl, by rw [← hC]; states; cells [Abs.ret, usp, h.rsp, Ctx.addr]; adi, fun h0 ↦ by rw [h0] at a40; simp at a40, by rw [c40]; exact hpj, fun i hi ↦ by
        rw [c40, cv]
        have := (pr.memR (mem_seg (M := U.M) (p := p + a) hi)).2
        simp only [decide_eq_false_iff_not] at this; omega⟩) fun D st3 hR3 hpc3 d1 d2 sd d4 ↦ ?_
    have dbp : D.r .rbp = BitVec.ofNat 64 e := by rw [d2 _ rfl, ← hC]; states; cells [Abs.ret, u16, h.f16]; exact ite_eq_right (by decide)
    have d12 : D.r .r12 = Z.v + BitVec.ofNat 64 (8 * p) := by rw [d2 _ rfl, ← hC]; states; cells [Abs.ret, u12, h.r12]
    have dbx : D.r .rbx = Z.b := by rw [d2 _ rfl, ← hC]; states; cells [Abs.ret, ubx, h.rbx]
    have d14 : D.r .r14 = BitVec.ofNat 64 a := by rw [d2 _ rfl, ← hC]; states; cells [Abs.ret, u14]
    refine go (ri := 0) (A := D.ret (k + 0)) (ls := []) E.hp w264 (by decide +kernel) hY rfl (hR3.ret _) (hpc3.trans hs2.2) trivial trivial trivial ?_
    -- the left part is as the partition left it
    have dl : ∀ i < a, D.M (.v (p + i)) = U.M (.v (p + i)) := fun i hi ↦ (sd.out _ (by omega) (.inl (by omega))).trans (cv _)
    have dP : ∀ i < a, D.M (.v (p + i)) ∈ Z.P := fun i hi ↦ by rw [dl i hi]; exact uP i (by omega)
    have duo : ∀ x, x ≠ .f 0 → Z.OkR x 1 → (∀ i, x ≠ .v i) → (∀ i, x ≠ .b i) → D.M x = B.M x := fun x h1 h2 h3 h4 ↦ ((d4 x h2 h3 h4 h1).trans (cM x h1)).trans (uo x h1 h2 h3 h4)
    have dk : ∀ x ∈ Z.P, D.M (.k x) = K x := fun x hx ↦ (duo (.k x) (by simp) ⟨rfl, hx⟩ (by simp) (by simp)).trans (h.hK x hx)
    have dg := (duo .g (by simp) rfl (by simp) (by simp)).trans h.hg
    have ds : Stb K (seg D.M .v p a) := by rw [seg_congr dl, pr.left]; exact h.hst.filter _
    have cu : seg C.M .v (p + a) (l - a) = seg U.M .v (p + a) (l - a) := seg_congr fun i _ ↦ cv _
    have ud : Ch Z U D p l := by
      refine ⟨?_, fun x i1 i2 i3 i4 i5 ↦ ?_⟩
      · have e1 : ∀ M : Loc → BitVec 64, seg M .v p l = seg M .v p a ++ seg M .v (p + a) (l - a) := fun M ↦ by
          have := seg_add (M := M) (mk := .v) (lo := p) (n := a) (n' := l - a)
          rwa [show a + (l - a) = l by omega] at this
        rw [e1, e1, seg_congr dl]
        exact (sd.perm.trans (by rw [cu])).append_left _
      · by_cases hv : ∃ i, x = .v i
        · obtain ⟨i, rfl⟩ := hv
          refine (sd.out i i1 (Classical.byContradiction fun hc ↦ i2 (i - p) (by omega) (by congr 1; omega))).trans (cv i)
        · exact (d4 x i1 (fun i hi ↦ hv ⟨i, hi⟩) i3 (i4 0 (by decide))).trans (cM x (i4 0 (by decide)))
    have fin : ∀ G : Abs, (∀ x, G.M x = D.M x) → G.r .rsp = D.r .rsp → EndC k Z K m G p a Q := fun G gM gsp H st' hR4 hpc4 ch srt dsp ↦ by
      have hr : ∀ i < l - a, H.M (.v (p + a + i)) = D.M (.v (p + a + i)) := fun i hi ↦ (ch.others (.v (p + a + i)) (show p + a + i + 1 ≤ Z.N by omega) (fun t ht ↦ by simp only [ne_eq, Loc.v.injEq]; omega) (by simp) (by simp) (by simp)).trans (gM _)
      have gs : seg G.M .v p a = seg U.M .v p a := (seg_congr fun i _ ↦ gM _).trans (seg_congr dl)
      have c0 : Ch Z D G p l := ⟨by rw [seg_congr fun i _ ↦ gM _], fun x _ _ _ _ _ ↦ gM x⟩
      refine cont H st' hR4 hpc4 (((pr.ch.trans ud).trans c0).trans (ch.sub (Nat.le_refl _) (by omega) hN)) (srt_parts srt (by rw [seg_congr hr]; exact sd.srt) al fun x hx y hy ↦ ?_) (dsp.trans (gsp.trans (d1.trans h.rsp.symm)))
      have hx := ch.perm.subset hx
      rw [gs] at hx
      rw [seg_congr hr] at hy
      have hy := sd.perm.subset hy
      rw [cu] at hy
      have x2 := (pr.memL hx).2
      have y2 := (pr.memR hy).2
      simp only [decide_eq_false_iff_not, decide_eq_true_eq] at x2 y2
      omega
    refine ⟨?_, ?_, trivial⟩
    all_goals
      intro st4 hR4 hc4 hs4
      cells [Abs.ret, d14, BitVec.toNat_ofNat] at hc4
      generalize hG : Cells.next _ _ _ = G at hR4
      have gM : ∀ x, G.M x = D.M x := fun x ↦ by rw [← hG]; states; cells [Abs.ret]
      have gsp : G.r .rsp = D.r .rsp := by rw [← hG]; states; cells [Abs.ret]
      have gv : ∀ i < a, G.M (.v (p + i)) ∈ Z.P := fun i hi ↦ by rw [gM]; exact dP i hi
      have gst : Stb K (seg G.M .v p a) := by rw [seg_congr fun i _ ↦ gM _]; exact ds
    · refine ih K G p a st4 Q ⟨by omega, by omega, by omega, by omega, gv, fun x hx ↦ (gM _).trans (dk x hx), gst, (gM _).trans dg, gsp.trans d1, ?_, ?_, ?_, ?_, ((gM _).trans (duo (.f 8) (by simp) (qw_ok E.hF rfl (by decide)) (by simp) (by simp))).trans h.f8, ?_⟩ hR4 hs4 (fin G gM gsp)
      · rw [← hG]; states; cells [Abs.ret, dbx]
      · rw [← hG]; states; cells [Abs.ret, d12]
      · rw [← hG]; states; cells [Abs.ret, d14]
      · rw [← hG]; states; cells [Abs.ret, dbp]
      · rw [gM, duo (.f 24) (by simp) (qw_ok E.hF rfl (by decide)) (by simp) (by simp)]
        rcases h.anc with h1 | ⟨h1, h2, h3, h4, h5⟩
        · exact .inl h1
        · have ea : G.M .a = B.M .a := (gM _).trans (duo .a (by simp) ⟨rfl, h1⟩ (by simp) (by simp))
          refine .inr ⟨h1, h2, h3, by rw [ea]; exact h4, fun i hi ↦ ?_⟩
          rw [ea, gM, dl i hi]
          obtain ⟨t, ht, e⟩ := of_seg (pr.memL (mem_seg (M := U.M) (p := p) hi)).1
          rw [← e]; exact h5 t ht
    · refine small16 E.hp E.hp8 E.hb E.hS8 E.hF.h2 E.hF.q E.hrq (K := K) (p := p) (l := a) ⟨by omega, by omega, by omega, gv, fun x hx ↦ (gM _).trans (dk x hx), gst, gsp.trans d1, ?_, ?_, ?_, (gM _).trans dg⟩ hR4 hs4 (fin G gM gsp)
      · rw [← hG]; states; cells [Abs.ret, d12]
      · rw [← hG]; states; cells [Abs.ret, d14]
      · rw [← hG]; states; cells [Abs.ret, dbx]

/-- **The loop sorts**, whatever the limit. -/
theorem turn (E : QE rt k k8 S Sc Z R m L) : ∀ e ≤ L, Turn k Z m e := by
  intro e
  have hY := E.hb.base.ok
  have hL := E.hL
  have start : ∀ {K : BitVec 64 → BitVec 64} {B C : Abs} {p l : Nat}, p + l ≤ Z.N → (∀ x, x ≠ .f 0 → Z.OkR x 1 → (∀ i, x ≠ .b i) → C.M x = B.M x) → Ch Z B C p l := fun hN hM ↦
    ⟨by rw [seg_congr fun i hi ↦ hM (.v _) (by simp) (show _ + 1 ≤ Z.N by omega) (by simp)], fun x i1 _ i3 i4 _ ↦ hM x (i4 0 (by decide)) i1 i3⟩
  induction e with
  | zero =>
    intro he K B p l st Q h hR hpc cont
    refine choose E.hp E.hb E.hF E.hm E.hS (by omega) h hR hpc (fun C st1 _ h1 hM csp hR1 hpc1 ↦ ?_) fun _ _ _ h0 ↦ absurd h0 (Nat.lt_irrefl 0)
    exact no_limit E.hp E.hb E.hF E.hd E.hS h1 hR1 hpc1 fun D st' hR2 hpc2 ch srt dsp ↦ cont D st' hR2 hpc2 ((start (K := K) h.hN hM).trans ch) srt (dsp.trans csp)
  | succ e ih =>
    intro he K B p l st Q h hR hpc cont
    refine choose E.hp E.hb E.hF E.hm E.hS (by omega) h hR hpc (fun _ _ h0 ↦ absurd h0 (Nat.succ_ne_zero e)) fun C st1 j _ jl h1 hax hM csp hR1 hpc1 ↦ ?_
    have next : ∀ D : Abs, Ch Z C D p l → D.r .rsp = Z.fb + 8#64 → EndC k Z K m D p l Q := fun D ch0 hD G st' hR2 hpc2 ch srt dsp ↦ cont G st' hR2 hpc2 (((start (K := K) h.hN hM).trans ch0).trans ch) srt (dsp.trans (hD.trans h.rsp.symm))
    refine pivoted E.hp hY E.hF ⟨Nat.succ_pos e, by omega⟩ jl h1 hax hR1 hpc1 (fun D st2 P0 pv dax ch _ hR2 hpc2 ↦ ?_) fun D st2 P0 pv hmin ch _ hR2 hpc2 ↦ ?_
    · exact turn_less E he (ih (by omega)) pv dax hR2 hpc2 (next D ch pv.rsp)
    · exact turn_le E (ih (by omega)) pv hmin hR2 hpc2 (next D ch pv.rsp)

end

end ProverAsm.Bus.X64.Sort.QsB
