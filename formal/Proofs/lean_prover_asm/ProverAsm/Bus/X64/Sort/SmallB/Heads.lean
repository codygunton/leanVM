module

public import ProverAsm.Bus.X64.Sort.SmallB.FoursS
public import ProverAsm.Bus.X64.Sort.Cells.Shift
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`, its small sort

`small_sorted`: from directive 17 with `n ≤ 32` words to the epilogue (689), the words sorted. The heads of the two halves come sorted into the scratch by two calls of `sort8_stable` (`16 ≤ n`), by two `sort4_stable` in line (`8 ≤ n`) or as one word each;
`halves_sorted` does the rest. `enter`, `leave`: the function's entry and its epilogue.
-/

namespace ProverAsm.Bus.X64.Sort.SmallB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

public section

/-- The frame inside `quicksort`, with the address that a call pushes. -/
@[expose] def rsFr : List Rg := [{ c := 13, al := [(.reg .rsp, 8), (.bin .sub .W64 (.reg .rsp) (.lit 8), 0)] }]
@[expose] def rsE : List Rg := [{ ro := true, al := [(.reg .r15, 0)] }, { al := [(.reg .rbx, 0)] }, { ro := true, al := [(.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8)), 0)] }, { al := [(.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .r12) (.lit 8)), 0)] }]

sym_walk wQ := run code jumpTargets [689, 449, 552] 17 (S0 rsFr)
sym_walk wC := run code jumpTargets [689] 29 (S0 rsFr)
sym_walk wD := run code jumpTargets [576, 595] 34 (S0 [])
sym_walk wE := run code jumpTargets [576, 595] 552 (S0 rsE)

/-- The label of `sort8_stable<&LeafBlock>`. -/
@[expose] def sort8Label : Kraken.Label := "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort12sort8_stableRNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf9LeafBlockNCINvMNtCsgFX3jaOk65H_5alloc5sliceSB19_11sort_by_keyjNCNCNvB1c_12build_leavess3_0s_0E0EB1e_"

/-- A part of a stable segment. -/
theorem stb_seg {K : BitVec 64 → BitVec 64} {M : Loc → BitVec 64} {mk : Nat → Loc} {lo n : Nat} (h : Stb K (seg M mk lo n)) (a b : Nat) (hab : a + b ≤ n) : Stb K (seg M mk (lo + a) b) := by
  rw [show n = a + (b + (n - a - b)) by omega, seg_add, seg_add] at h
  exact (List.pairwise_append.mp (List.pairwise_append.mp h).2.1).1

variable [Host] {rt : Runtime} {k k8 S : Nat} {Z : Ctx} {A B : Abs} {m : MachineData} {R : BitVec 64} {lo n d t : Nat} {K : BitVec 64 → BitVec 64} {Q : MachineState → Prop}

/-- **A call of `sort8_stable`** in `quicksort`, at its first directive. -/
theorem call8 (hp8 : Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure02.code k8) (hb : Body rt S 96 Z R m) (hS : 168 ≤ S) (hh2 : Z.h2 = 0) (hq : 8 ≤ Z.q) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Kraken.label! sort8Label) (hsp : B.r .rsp = Z.fb)
    (hg : B.M .g = (Kraken.label! "memcpy").toBitVec) (hK : ∀ p ∈ Z.P, B.M (.k p) = K p) (hv : lo + 8 ≤ Z.N) (hd : d + 8 ≤ Z.NB) (ht : t + 8 ≤ Z.NB) (hdt : d + 8 ≤ t ∨ t + 8 ≤ d)
    (hdi : B.r .rdi = Z.v + BitVec.ofNat 64 (8 * lo)) (hsi : B.r .rsi = Z.b + BitVec.ofNat 64 (8 * d)) (hdx : B.r .rdx = Z.b + BitVec.ofNat 64 (8 * t)) (hP : ∀ i < 8, B.M (.v (lo + i)) ∈ Z.P) (hst : Stb K (seg B.M .v lo 8))
    (cont : ∀ D st', Rel Z D m st'.data → st'.pc = retOf st.data → D.r .rsp = Z.fb + 8#64 → (∀ r, calleeSaved r = true → D.r r = B.r r) → Srt K (seg D.M .b d 8) → (seg D.M .b d 8).Perm (seg B.M .v lo 8) → (∀ i < Z.N, D.M (.v i) = B.M (.v i)) →
      (∀ i < Z.NB, i < d ∨ d + 8 ≤ i → i < t ∨ t + 8 ≤ i → D.M (.b i) = B.M (.b i)) → (∀ l, Z.OkR l 1 → (∀ i, l ≠ .v i) → (∀ i, l ≠ .b i) → l ≠ .f 0 → D.M l = B.M l) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨C, h1, h2, h3, h4, h5, -, h6⟩ := hb.call hR hsp hg (Sc := 72) (by omega) (by decide) none (by simp)
  have hl : Kraken.label! sort8Label = Host.addrOf (k8 + 0) := hp8.label (j := 0) rfl
  have hY : ((Z.anc none).frame Z.fb 0 0 0 8).N = Z.N := rfl
  refine Sort8B.sort8_fn hp8 h1 (Nat.le_refl _) (K := K) (lo := lo) (d := d) (t := t) (fun p hp ↦ (h5 p hp).trans (hK p hp)) hv hd ht hdt ((h2 _).trans hdi) ((h2 _).trans hsi) ((h2 _).trans hdx) (fun i hi ↦ by rw [h3 _ (by omega)]; exact hP i hi)
    (by rw [seg_congr (fun i hi ↦ h3 _ (by omega))]; exact hst) (by rw [hpc, hl, Nat.add_zero]) fun A' st' p s1 s2 s3 s4 ↦ ?_
  obtain ⟨q1, D, q2, q3, q4, q5, q6⟩ := h6 A' st' p
  have eb : seg D.M .b d 8 = seg A'.M .b d 8 := seg_congr fun i hi ↦ q5 _ (by omega)
  refine cont D st' q2 q1 ?_ (fun r hr ↦ ?_) (by rw [eb]; exact s1) ?_ (fun i hi ↦ ?_) (fun i hi i1 i2 ↦ ?_) fun l hl n1 n2 n3 ↦ q6 l hl n1 n2 n3 (fun i hi he ↦ ?_) fun i hi he ↦ ?_
  · rw [q3, p.rsp, h2, hsp]
  · rw [q3, p.saved r hr, h2]
  · rw [eb, ← seg_congr (M := B.M) (M' := C.M) (fun i hi ↦ h3 _ (by omega))]; exact s2
  · rw [q4 i hi, s3 i hi, h3 i hi]
  · rw [q5 i hi, s4 i hi i1 i2, h4 i hi]
  · subst he; have := hl.2.1; omega
  · subst he; have := hl.2; omega

/-- **What `quicksort` does to its frame's cells** from its first directives to its epilogue: the `n` words of the slice from `lo` are sorted; the scratch and the frame's words below `48` may change. -/
structure Done (Z : Ctx) (K : BitVec 64 → BitVec 64) (A D : Abs) (lo n : Nat) : Prop where
  srt : Srt K (seg D.M .v lo n)
  perm : (seg D.M .v lo n).Perm (seg A.M .v lo n)
  others : ∀ l, Z.OkR l 1 → (∀ t < n, l ≠ .v (lo + t)) → (∀ t, l ≠ .b t) → (∀ o < 48, l ≠ .f o) → (∀ o < 48, l ≠ .f4 o) → D.M l = A.M l
  rsp : D.r .rsp = A.r .rsp

/-- What the small sort starts with (directive 17). -/
structure SmallPre (Z : Ctx) (K : BitVec 64 → BitVec 64) (A : Abs) (lo n : Nat) : Prop where
  hn : n ≤ 32
  hv : lo + n ≤ Z.N
  hb : n + 16 ≤ Z.NB
  hP : ∀ i < n, A.M (.v (lo + i)) ∈ Z.P
  hK : ∀ p ∈ Z.P, A.M (.k p) = K p
  hst : Stb K (seg A.M .v lo n)
  hsp : A.r .rsp = Z.fb + 8#64
  h15 : A.r .r15 = Z.v + BitVec.ofNat 64 (8 * lo)
  h14 : A.r .r14 = BitVec.ofNat 64 n
  hbx : A.r .rbx = Z.b
  hg : A.M .g = (Kraken.label! "memcpy").toBitVec

omit [Host] in
theorem rsFr_ok (hF : Z.F = 104) (hh2 : Z.h2 = 0) (hq : 104 ≤ Z.q) : OkAll Z [.f 0] rsFr := by
  simp only [rsFr, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF, hh2, and_true, true_and]; exact ⟨⟨by decide, .inr trivial⟩, by omega, .inr (Nat.le_refl _), .inl hq⟩
theorem rsFr_al {ls : List Loc} (hsp : A.r .rsp = Z.fb + 8#64) : AlAll Z A ls [.f 0] rsFr := by
  simp only [rsFr, AlAll, AlOne, and_true]; cells [Ctx.addr, hsp]; exact ⟨by adi, by adi⟩

set_option maxHeartbeats 2000000 in
/-- **The heads of the halves, then the rest.** -/
theorem small_sorted (hp : Placed code k) (hp8 : Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure02.code k8) (hb : Body rt S 96 Z R m) (hS : 168 ≤ S) (hh2 : Z.h2 = 0) (hq : 104 ≤ Z.q) (c : SmallPre Z K A lo n) {st : MachineState} (hR : Rel Z A m st.data)
    (hpc : st.pc = Host.addrOf (k + 17)) (cont : ∀ D st', Rel Z D m st'.data → st'.pc = Host.addrOf (k + 689) → Done Z K A D lo n → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hY := hb.base.ok
  have hF : Z.F = 104 := hb.F'
  have hvs := hY.vs
  have hbs := hY.bs
  obtain ⟨hn, hv, hNB, hP, hK, hst, hsp, h15, h14, hbx, hg⟩ := c
  obtain ⟨h, eh⟩ : ∃ h, n / 2 = h := ⟨_, rfl⟩
  have hn2 : n = h + h ∨ n = h + h + 1 := by omega
  -- the rest, from `p` sorted words in each half
  have fin : ∀ p B st', 2 ≤ n → 0 < p → p ≤ h → Rel Z B m st'.data → (∀ i < n, B.M (.v (lo + i)) = A.M (.v (lo + i))) → (∀ l, Z.OkR l 1 → (∀ i, l ≠ .v i) → (∀ i, l ≠ .b i) → (∀ o < 48, l ≠ .f o) → B.M l = A.M l) → (∀ i < Z.N, B.M (.v i) = A.M (.v i)) →
      B.r .rsp = Z.fb + 8#64 → B.r .r15 = Z.v + BitVec.ofNat 64 (8 * lo) → B.r .r14 = BitVec.ofNat 64 n → B.r .rbx = Z.b → B.r .r12 = BitVec.ofNat 64 h → B.r .rdx = BitVec.ofNat 64 (n - h) → B.r .rcx = BitVec.ofNat 64 p →
      Srt K (seg B.M .b 0 p) → (seg B.M .b 0 p).Perm (seg A.M .v lo p) → Srt K (seg B.M .b h p) → (seg B.M .b h p).Perm (seg A.M .v (lo + h) p) →
      (p = h ∧ st'.pc = Host.addrOf (k + 595) ∨ p < h ∧ st'.pc = Host.addrOf (k + 576) ∧ B.r .rsi = BitVec.ofNat 64 p ∧ B.r .rax = BitVec.ofNat 64 (8 * p)) → Eventually (step1 Host.exe) Q st' := by
    intro p B st' n2 p0 ph hR2 hvB ho hvN b1 b2 b3 b4 b5 b6 b7 s1 q1 s2 q2 hpc2
    have es : ∀ a m, a + m ≤ n → seg B.M .v (lo + a) m = seg A.M .v (lo + a) m := fun a m h ↦ seg_congr fun i hi ↦ by rw [Nat.add_assoc]; exact hvB _ (by omega)
    have e0 := es 0 n (by omega)
    have e1 := es 0 p (by omega)
    have e2 := es h p (by omega)
    rw [Nat.add_zero] at e0 e1
    refine halves_sorted (K := K) (lo := lo) (n := n) (p := p) hp hY hF hh2 hq n2 hn hv hNB (fun i hi ↦ by rw [hvB i hi]; exact hP i hi) (fun p hp ↦ (ho (.k p) ⟨rfl, hp⟩ (by simp) (by simp) (by simp)).trans (hK p hp)) (by rw [e0]; exact hst) b1 b2 b3 b4 (by rw [eh]; exact b5)
      (by rw [eh]; exact b6) b7 p0 (by omega) s1 (by rw [e1]; exact q1) (by rw [eh]; exact s2) (by rw [eh, e2]; exact q2) hR2 (by rw [eh]; exact hpc2) fun D st3 hR3 hpc3 g ↦ ?_
    refine cont D st3 hR3 hpc3 ⟨g.srt, by rw [← e0]; exact g.perm, fun l hl h1 h2 h3 h4 ↦ ?_, g.rsp.trans (b1.trans hsp.symm)⟩
    rw [g.others l h1 (fun t _ ↦ h2 t) h3]
    by_cases hlv : ∃ i, l = .v i
    · obtain ⟨i, rfl⟩ := hlv; exact hvN i hl
    · exact ho l hl (fun i he ↦ hlv ⟨i, he⟩) h2 h3
  refine go (ri := 29) (A := A.ret (k + 29)) (ls := [.f 0]) hp wQ (by decide +kernel) hY rfl (hR.ret _) hpc (rsFr_ok hF hh2 hq) (by simp [rsFr, ApAll, ApOne]) (rsFr_al (A := A.ret (k + 29)) hsp) ?_
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  all_goals
    intro st' hR2 hc2 hs2
    cells [Abs.ret, h14, BitVec.toNat_ofNat] at hc2 hs2
    generalize hB : Cells.next _ _ _ = B at hR2
    have bM : ∀ l, l ≠ .f 0 → B.M l = A.M l := fun l hl ↦ by rw [← hB]; states; cells [Abs.ret, hl]
    have br : ∀ r ∈ [Reg64.rbx, .r14, .r15], B.r r = A.r r := fun r hr ↦ by rw [← hB]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (states; cells [Abs.ret])
  · -- fewer than two words
    have e : n < 2 := by omega
    have ev : seg B.M .v lo n = seg A.M .v lo n := seg_congr fun i _ ↦ bM _ (by simp)
    refine cont B st' hR2 hs2 ⟨?_, by rw [ev], fun l _ _ _ h _ ↦ bM l (h 0 (by decide)), by rw [← hB]; states; cells [Abs.ret]⟩
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
  · -- one word in each half
    have e : n ≤ 7 ∧ 2 ≤ n := by rw [ofN_inj (by omega) (by decide)] at hc2; omega
    have b12 : B.r .r12 = BitVec.ofNat 64 h := by rw [← hB]; states; cells [Abs.ret, h14]; rw [shr_nat (by omega) (by decide)]; exact congrArg _ eh
    have b15 := (br .r15 (by simp)).trans h15; have b14 := (br .r14 (by simp)).trans h14; have bbx := (br .rbx (by simp)).trans hbx
    have bsp : B.r .rsp = Z.fb + 8#64 := by rw [← hB]; states; cells [Abs.ret, hsp]
    refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.v lo, .b 0, .v (lo + h), .b h]) hp wE (by decide +kernel) hY rfl (hR2.ret _) hs2 ?_ ?_ ?_ ?_
    · simp only [rsE, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, Nat.lt_add_one]; omega
    · simp only [rsE, ApAll, ApOne, Loc.Apart, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, and_true, true_and]; omega
    · simp only [rsE, AlAll, AlOne, and_true]; cells [Abs.ret, oi_zero, Ctx.addr, b15, b12, bbx]; exact ⟨trivial, (BitVec.add_zero _).symm, by adr, by adr⟩
    · refine ⟨fun st2 hR3 hc3 hs3 ↦ ?_, fun st2 hR3 hc3 hs3 ↦ ?_, trivial⟩
      all_goals
        cells [Abs.ret, b12, BitVec.toNat_ofNat] at hc3
        generalize hC : Cells.next _ _ _ = C at hR3
        have n0 : ¬ 0 = h := by omega
        have c0 : C.M (.b 0) = A.M (.v lo) := by rw [← hC]; states; cells [Abs.ret, n0]; exact bM _ (by simp)
        have c1 : C.M (.b h) = A.M (.v (lo + h)) := by rw [← hC]; states; cells [Abs.ret]; exact bM _ (by simp)
        have co : ∀ l, (∀ i, l ≠ .b i) → l ≠ .f 0 → C.M l = A.M l := fun l h1 h2 ↦ by rw [← hC]; states; cells [Abs.ret, h1]; exact bM _ h2
        have cr : ∀ r ∈ [Reg64.rsp, .r15, .r14, .rbx, .r12], C.r r = B.r r := fun r hr ↦ by rw [← hC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
        have cdx : C.r .rdx = BitVec.ofNat 64 (n - h) := by rw [← hC]; states; cells [Abs.ret, b14, b12]; adr
        have ccx : C.r .rcx = BitVec.ofNat 64 1 := by rw [← hC]; states; cells [Abs.ret]
        have s1 : ∀ M mk a, seg M mk a 1 = [M (mk a)] := fun M mk a ↦ rfl
        refine fin 1 C st2 e.2 (by decide) (by omega) hR3 (fun i _ ↦ co _ (by simp) (by simp)) (fun l _ _ h2 h3 ↦ co l h2 (h3 0 (by decide))) (fun i _ ↦ co _ (by simp) (by simp)) ((cr _ (by simp)).trans bsp) ((cr _ (by simp)).trans b15) ((cr _ (by simp)).trans b14)
          ((cr _ (by simp)).trans bbx) ((cr _ (by simp)).trans b12) cdx ccx (by rw [s1]; exact List.pairwise_singleton _ _) (by rw [s1, s1, c0]) (by rw [s1]; exact List.pairwise_singleton _ _) (by rw [s1, s1, c1]) ?_
      · exact .inl ⟨by omega, hs3⟩
      · exact .inr ⟨by omega, hs3, by rw [← hC]; states; cells [Abs.ret], by rw [← hC]; states; cells [Abs.ret]; try rfl⟩
  · -- four words in each half
    have e : n ≤ 15 ∧ 8 ≤ n := by rw [ofN_inj (by omega) (by decide), ofN_inj (by omega) (by decide)] at hc2; omega
    have b12 : B.r .r12 = BitVec.ofNat 64 h := by rw [← hB]; states; cells [Abs.ret, h14]; rw [shr_nat (by omega) (by decide)]; exact congrArg _ eh
    have b15 := (br .r15 (by simp)).trans h15; have b14 := (br .r14 (by simp)).trans h14; have bbx := (br .rbx (by simp)).trans hbx
    have bsp : B.r .rsp = Z.fb + 8#64 := by rw [← hB]; states; cells [Abs.ret, hsp]
    have bv : ∀ i, B.M (.v i) = A.M (.v i) := fun i ↦ bM _ (by simp)
    have bk : (fun p ↦ B.M (.k p)) = fun p ↦ A.M (.k p) := funext fun p ↦ bM _ (by simp)
    refine fours_small (lo := lo) (h := h) (n := n) hp hY hF hh2 hq (by omega) hn2 hn hv (by omega) (fun i hi ↦ by rw [bv]; exact hP i hi) bsp b15 b14 bbx b12 hR2 hs2 fun C st2 hR3 g hpc3 ↦ ?_
    have four4 : ∀ a, a + 4 ≤ n → ∀ T : Nat → BitVec 64, T 0 = four (fun p ↦ B.M (.k p)) (fun i ↦ B.M (.v (lo + a + i))) 0 → T 1 = four (fun p ↦ B.M (.k p)) (fun i ↦ B.M (.v (lo + a + i))) 1 → T 2 = four (fun p ↦ B.M (.k p)) (fun i ↦ B.M (.v (lo + a + i))) 2 →
        T 3 = four (fun p ↦ B.M (.k p)) (fun i ↦ B.M (.v (lo + a + i))) 3 → Srt K [T 0, T 1, T 2, T 3] ∧ [T 0, T 1, T 2, T 3].Perm (seg A.M .v (lo + a) 4) := by
      intro a ha T t0 t1 t2 t3
      have hs := stb_seg hst a 4 ha
      have ek : ∀ x ∈ seg A.M .v (lo + a) 4, A.M (.k x) = K x := fun x hx ↦ by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact hK _ (by rw [Nat.add_assoc]; exact hP _ (by have := List.mem_range.mp hi; omega))
      have hs' := stbK ek hs
      simp only [bk, bv] at t0 t1 t2 t3
      obtain ⟨r1, r2⟩ := four_srt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + a + i))) hs'
      rw [t0, t1, t2, t3]
      exact ⟨srtK (fun x hx ↦ (ek x (r2.subset hx)).symm) r1, r2⟩
    obtain ⟨x1, x2⟩ := four4 0 (by omega) (fun i ↦ C.M (.b i)) g.l0 g.l1 g.l2 g.l3
    obtain ⟨y1, y2⟩ := four4 h (by omega) (fun i ↦ C.M (.b (h + i))) g.r0 g.r1 g.r2 g.r3
    have s0 : seg C.M .b 0 4 = [C.M (.b 0), C.M (.b 1), C.M (.b 2), C.M (.b 3)] := by simp [seg, List.range, List.range.loop]
    have cv : ∀ l, (∀ i, l ≠ .b i) → (∀ o < 48, l ≠ .f o) → C.M l = A.M l := fun l h1 h2 ↦ (g.others l (fun _ _ ↦ h1 _) (fun _ _ ↦ h1 _) (h2 _ (by decide)) (h2 _ (by decide))).trans (bM l (h2 _ (by decide)))
    exact fin 4 C st2 (by omega) (by decide) (by omega) hR3 (fun i _ ↦ cv _ (by simp) (by simp)) (fun l _ _ h2 h3 ↦ cv l h2 h3) (fun i _ ↦ cv _ (by simp) (by simp)) ((g.regs _ (by simp)).trans bsp) ((g.regs _ (by simp)).trans b15) ((g.regs _ (by simp)).trans b14)
      ((g.regs _ (by simp)).trans bbx) ((g.regs _ (by simp)).trans b12) g.rdx g.rcx (by rw [s0]; exact x1) (by rw [s0]; exact x2) y1 y2 hpc3
  · -- eight words in each half
    have e : 16 ≤ n := by rw [ofN_inj (by omega) (by decide)] at hc2; omega
    have bsp : B.r .rsp = Z.fb := by rw [← hB]; states; cells [Abs.ret, hsp]; adr
    have b12 : B.r .r12 = BitVec.ofNat 64 h := by rw [← hB]; states; cells [Abs.ret, h14]; rw [shr_nat (by omega) (by decide)]; exact congrArg _ eh
    have b15 := (br .r15 (by simp)).trans h15; have b14 := (br .r14 (by simp)).trans h14; have bbx := (br .rbx (by simp)).trans hbx
    have bv : ∀ i, B.M (.v i) = A.M (.v i) := fun i ↦ bM _ (by simp)
    have esg : ∀ a b, seg B.M .v a b = seg A.M .v a b := fun a b ↦ List.map_congr_left fun i _ ↦ bv _
    refine call8 (K := K) (lo := lo) (d := 0) (t := n) hp8 hb hS hh2 (by omega) hR2 hs2.1 bsp ((bM _ (by simp)).trans hg) (fun p hp ↦ (bM _ (by simp)).trans (hK p hp)) (by omega) (by omega) (by omega) (by omega) (by rw [← hB]; states; cells [Abs.ret, h15])
      (by rw [← hB]; states; cells [Abs.ret, hbx]; exact (BitVec.add_zero _).symm) (by rw [← hB]; states; cells [Abs.ret, hbx, h14]; adr) (fun i hi ↦ by rw [bv]; exact hP _ (by omega)) (by rw [esg]; exact stb_seg hst 0 8 (by omega)) fun C st2 hR3 hpc3 c1 c2 c3 c4 c5 c6 c7 ↦ ?_
    rw [esg] at c4
    have hpc3 := hpc3.trans hs2.2
    have c15 := (c2 .r15 rfl).trans b15; have c14 := (c2 .r14 rfl).trans b14; have cbx := (c2 .rbx rfl).trans bbx; have c12 := (c2 .r12 rfl).trans b12
    refine go (ri := 34) (A := C.ret (k + 34)) (ls := [.f 0]) hp wC (by decide +kernel) hY rfl (hR3.ret _) hpc3 (rsFr_ok hF hh2 hq) (by simp [rsFr, ApAll, ApOne]) (rsFr_al (A := C.ret (k + 34)) c1) ?_
    refine ⟨fun st3 hR4 _ hs4 ↦ ?_, trivial⟩
    generalize hD : Cells.next _ _ _ = D at hR4
    have dM : ∀ l, l ≠ .f 0 → D.M l = C.M l := fun l hl ↦ by rw [← hD]; states; cells [Abs.ret, hl]
    have dr : ∀ r ∈ [Reg64.rbx, .r14, .r15, .r12], D.r r = C.r r := fun r hr ↦ by rw [← hD]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
    have dsp : D.r .rsp = Z.fb := by rw [← hD]; states; cells [Abs.ret, c1]; adr
    have dv : ∀ i, i < Z.N → D.M (.v i) = A.M (.v i) := fun i hi ↦ (dM _ (by simp)).trans ((c5 i hi).trans (bv i))
    have dsg : ∀ a b, a + b ≤ Z.N → seg D.M .v a b = seg A.M .v a b := fun a b h ↦ seg_congr fun i hi ↦ dv _ (by omega)
    have cA : ∀ l, Z.OkR l 1 → (∀ i, l ≠ .v i) → (∀ i, l ≠ .b i) → l ≠ .f 0 → C.M l = A.M l := fun l h1 h2 h3 h4 ↦ (c7 l h1 h2 h3 h4).trans (bM l h4)
    refine call8 (K := K) (lo := lo + h) (d := h) (t := n + 8) hp8 hb hS hh2 (by omega) hR4 hs4.1 dsp ((dM _ (by simp)).trans ((cA .g rfl (by simp) (by simp) (by simp)).trans hg)) (fun p hp ↦ (dM _ (by simp)).trans ((cA (.k p) ⟨rfl, hp⟩ (by simp) (by simp) (by simp)).trans (hK p hp))) (by omega) (by omega) (by omega) (by omega)
      (by rw [← hD]; states; cells [Abs.ret, c15, c12]; adr) (by rw [← hD]; states; cells [Abs.ret, cbx, c12]; adr) (by rw [← hD]; states; cells [Abs.ret, cbx, c14]; adr) (fun i hi ↦ by rw [dv _ (by omega), Nat.add_assoc]; exact hP _ (by omega)) (by rw [dsg _ _ (by omega)]; exact stb_seg hst h 8 (by omega))
      fun E st4 hR5 hpc5 e1 e2 e3 e4 e5 e6 e7 ↦ ?_
    rw [dsg _ _ (by omega)] at e4
    have hpc5 := hpc5.trans hs4.2
    have e15 := (e2 .r15 rfl).trans ((dr _ (by simp)).trans c15); have e14 := (e2 .r14 rfl).trans ((dr _ (by simp)).trans c14); have ebx := (e2 .rbx rfl).trans ((dr _ (by simp)).trans cbx); have e12 := (e2 .r12 rfl).trans ((dr _ (by simp)).trans c12)
    have h16 : ∀ i < 8, E.M (.b i) = C.M (.b i) := fun i hi ↦ (e6 i (by omega) (.inl (by omega)) (.inl (by omega))).trans (dM _ (by simp))
    have e0 : seg E.M .b 0 8 = seg C.M .b 0 8 := seg_congr fun i hi ↦ by rw [Nat.zero_add]; exact h16 i hi
    refine go (ri := 0) (A := E.ret (k + 0)) (ls := []) hp wD (by decide +kernel) hY rfl (hR5.ret _) hpc5 trivial trivial trivial ?_
    refine ⟨fun st5 hR6 hc6 hs6 ↦ ?_, fun st5 hR6 hc6 hs6 ↦ ?_, trivial⟩
    all_goals
      cells [Abs.ret, e12, BitVec.toNat_ofNat] at hc6
      generalize hG : Cells.next _ _ _ = G at hR6
      have gM : ∀ l, G.M l = E.M l := fun l ↦ by rw [← hG]; states; cells [Abs.ret]
      have gr : ∀ r ∈ [Reg64.rsp, .rbx, .r14, .r15, .r12], G.r r = E.r r := fun r hr ↦ by rw [← hG]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
      have gs : ∀ mk a b, seg G.M mk a b = seg E.M mk a b := fun mk a b ↦ List.map_congr_left fun i _ ↦ gM _
      have gv : ∀ i, i < Z.N → G.M (.v i) = A.M (.v i) := fun i hi ↦ by rw [gM, e5 i hi, dv i hi]
      refine fin 8 G st5 (by omega) (by decide) (by omega) hR6 (fun i hi ↦ gv _ (by omega)) (fun l h1 h2 h3 h4 ↦ ?_) gv ((gr _ (by simp)).trans e1) ((gr _ (by simp)).trans e15) ((gr _ (by simp)).trans e14) ((gr _ (by simp)).trans ebx) ((gr _ (by simp)).trans e12)
        (by rw [← hG]; states; cells [Abs.ret, e14, e12]; adr) (by rw [← hG]; states; cells [Abs.ret]) (by rw [gs, e0]; exact c3) (by rw [gs, e0]; exact c4) (by rw [gs]; exact e3) (by rw [gs]; exact e4) ?_
      · rw [gM, e7 l h1 h2 h3 (h4 0 (by decide)), dM l (h4 0 (by decide)), cA l h1 h2 h3 (h4 0 (by decide))]
    · exact .inr ⟨by omega, hs6, by rw [← hG]; states; cells [Abs.ret], by rw [← hG]; states; cells [Abs.ret]; try rfl⟩
    · exact .inl ⟨by omega, hs6⟩

end

#guard_axioms call8
#guard_axioms small_sorted

end ProverAsm.Bus.X64.Sort.SmallB
