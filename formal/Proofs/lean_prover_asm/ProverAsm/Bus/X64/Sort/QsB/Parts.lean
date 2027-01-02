module

public import ProverAsm.Bus.X64.Sort.QsB.Pivot
public meta import ProverAsm.Bus.X64.Sort.QsB.Pivot
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`: from the pivot to the two parts

`pivoted`: from the pivot's place (81) to one of the two partitions. `less_part`: the partition by keys below the pivot's, to the recursion (251). `le_part`: the one by keys not above it, to the loop's next turn (427), or to the epilogue when no word is left.
`PR`: the part's words are then those with `q`, in their order, and after them the others, in their order.
-/

namespace ProverAsm.Bus.X64.Sort.QsB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

@[expose] public section

def rsG : List Rg := rsQ ++ [{ ro := true, al := [(.label "memcpy@GOTPCREL", 0)] }]

/-- **A partition done**: `a` words with `q`, then the others. -/
structure PR (Z : Ctx) (B U : Abs) (p l a : Nat) (q : BitVec 64 → Bool) : Prop where
  al : a ≤ l
  left : seg U.M .v p a = (seg B.M .v p l).filter q
  right : seg U.M .v (p + a) (l - a) = (seg B.M .v p l).filter fun x ↦ !q x
  others : ∀ x, x ≠ .f 0 → Z.OkR x 1 → (∀ t < l, x ≠ .v (p + t)) → (∀ t, x ≠ .b t) → U.M x = B.M x

end

public section

sym_walk w81 := run code jumpTargets [92, 97] 81 (S0 rsPv)
sym_walk w92 := run code jumpTargets [97, 269] 92 (S0 rsAn)
sym_walk w97 := run code jumpTargets [104, 723] 97 (S0 rsQ)
sym_walk w269 := run code jumpTargets [277, 723] 269 (S0 rsQ)
sym_walk w173 := run code jumpTargets [] 173 (S0 rsG)
sym_walk w346 := run code jumpTargets [] 346 (S0 rsG)

variable [Host] {rt : Runtime} {k S Sc : Nat} {Z : Ctx} {K : BitVec 64 → BitVec 64} {A B C D U W : Abs} {m : MachineData} {R : BitVec 64} {p l e j : Nat} {P0 : BitVec 64} {Q : MachineState → Prop} {q : BitVec 64 → Bool} {a : Nat}

omit [Host] in
theorem PR.perm (h : PR Z B U p l a q) : (seg U.M .v p l).Perm (seg B.M .v p l) := by
  have := h.al
  rw [show l = a + (l - a) by omega, seg_add, h.left, ← show l = a + (l - a) by omega, h.right]
  exact parts_perm _

omit [Host] in
/-- The parts from the scratch. -/
theorem parts_of {L : Nat → Bool} (hL : ∀ i, L i = q (B.M (.v (p + i)))) (h : PL L B W p l l) (h1 : ∀ t < lp L l, U.M (.v (p + t)) = W.M (.b t)) (h2 : ∀ t < l - lp L l, U.M (.v (p + lp L l + t)) = W.M (.b (l - 1 - t))) :
    seg U.M .v p (lp L l) = (seg B.M .v p l).filter q ∧ seg U.M .v (p + lp L l) (l - lp L l) = (seg B.M .v p l).filter fun x ↦ !q x := by
  have e1 := left_part (F := fun i ↦ W.M (.b i)) (X := fun i ↦ B.M (.v (p + i))) hL h.pt l (Nat.le_refl _)
  have e2 := right_part (F := fun i ↦ W.M (.b i)) (X := fun i ↦ B.M (.v (p + i))) hL h.pt l (Nat.le_refl _)
  exact ⟨(List.map_congr_left fun t ht ↦ h1 t (List.mem_range.mp ht)).trans e1, (List.map_congr_left fun t ht ↦ h2 t (List.mem_range.mp ht)).trans e2⟩

set_option maxHeartbeats 4000000 in
/-- **From the pivot's place** (81) to a partition. -/
theorem pivoted (hp : Placed code k) (hY : Z.Ok) (hF : QF Z) (he : 0 < e ∧ e ≤ 16) (jl : j < l) (h : LS Z K B p l e) (hax : B.r .rax = Z.v + BitVec.ofNat 64 (8 * (p + j))) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Host.addrOf (k + 81))
    (c1 : ∀ C st' P0, PV Z K C p l (e - 1) j P0 → C.r .rax = P0 → Ch Z B C p l → (∀ i, C.M (.v i) = B.M (.v i)) → Rel Z C m st'.data → st'.pc = Host.addrOf (k + 97) → Eventually (step1 Host.exe) Q st')
    (c2 : ∀ C st' P0, PV Z K C p l (e - 1) j P0 → (∀ i < l, (K P0).toNat ≤ (K (C.M (.v (p + i)))).toNat) → Ch Z B C p l → (∀ i, C.M (.v i) = B.M (.v i)) → Rel Z C m st'.data → st'.pc = Host.addrOf (k + 269) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hN := h.hN; have hNB := h.hNB; have l33 := h.l33; have ln := h.ln
  have hvs := hY.vs
  have hpj := h.hP j jl
  have sj : bop .shr .W64 (BitVec.ofNat 64 (8 * j)) 3#64 = BitVec.ofNat 64 j := (shr_nat (j := 3) (by omega) (by decide)).trans (by congr 1; omega)
  have dj : Z.v + BitVec.ofNat 64 (8 * (p + j)) - (Z.v + BitVec.ofNat 64 (8 * p)) = BitVec.ofNat 64 (8 * j) := by adr
  have dec : ∀ e < 17, 0 < e → Sym.bytesOf (bop .sub .W32 (BitVec.ofNat 64 e) 1#64) 0 4 = BitVec.ofNat 64 (e - 1) := by decide +kernel
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.f 0, .f4 16, .f 24, .v (p + j)]) hp w81 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsPv, rsQ, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h2, hF.q, and_true, true_and]; and_intros <;> first | omega | trivial | (left; trivial) | (right; trivial)
  · simp [rsPv, rsQ, ApAll, ApOne, Loc.Apart]
  · simp only [rsPv, rsQ, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, Ctx.addr, oi_zero, h.rsp, hax]
    all_goals adi
  · refine ⟨?_, ?_, trivial⟩
    all_goals
      intro st1 hR1 hc1 hs1
      cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd] at hc1
      generalize hC : Cells.next _ _ _ = C at hR1
      have cM : ∀ x, x ≠ .f 32 → x ≠ .f 40 → x ≠ .f4 16 → C.M x = B.M x := fun x h1 h2 h3 ↦ by rw [← hC]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, h1, h2, h3]
      have cv : ∀ i, C.M (.v i) = B.M (.v i) := fun i ↦ cM _ (by simp) (by simp) (by simp)
      have pv : PV Z K C p l (e - 1) j (B.M (.v (p + j))) := by
        refine ⟨l33, ln, hN, hNB, fun i hi ↦ by rw [cv]; exact h.hP i hi, fun x hx ↦ (cM _ (by simp) (by simp) (by simp)).trans (h.hK x hx), by rw [seg_congr fun i _ ↦ cv _]; exact h.hst, (cM _ (by simp) (by simp) (by simp)).trans h.hg, ?_, ?_, ?_, ?_, (cM _ (by simp) (by simp) (by simp)).trans h.f8, ?_, jl, cv _, ?_, ?_, ?_, ?_⟩
        · rw [← hC]; states; cells [Abs.ret, h.rsp]
        · rw [← hC]; states; cells [Abs.ret, h.rbx]
        · rw [← hC]; states; cells [Abs.ret, h.r12]
        · rw [← hC]; states; cells [Abs.ret, h.r13]
        · rw [cM _ (by simp) (by simp) (by simp), cM _ (by simp) (by simp) (by simp)]
          rcases h.anc with h1 | ⟨h1, h2, h3, h4, h5⟩
          · exact .inl h1
          · exact .inr ⟨h1, h2, h3, h4, fun i hi ↦ by rw [cv]; exact h5 i hi⟩
        · rw [← hC]; states; cells [Abs.ret, hax, h.r12, dj, sj]
        · rw [← hC]; states; cells [Abs.ret, hax, h.r12, dj, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff]
        · rw [← hC]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff]
        · rw [← hC]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, h.rbp, Loc.f4.injEq]; exact dec e (by omega) he.1
      have cax : C.r .rax = B.M (.v (p + j)) := by rw [← hC]; states; cells [Abs.ret]
      have cch : Ch Z B C p l := ⟨by rw [seg_congr fun i _ ↦ cv _], fun x _ _ _ h4 h5 ↦ cM x (h4 _ (by decide)) (h4 _ (by decide)) (h5 _ (by decide))⟩
    · exact c1 C st1 _ pv cax cch cv hR1 hs1
    · -- an ancestor's pivot
      obtain ⟨h1, h2, h3, h4, h5⟩ := pv.anc.resolve_left (by rw [cM _ (by simp) (by simp) (by simp)]; exact hc1)
      refine go (ri := 0) (A := C.ret (k + 0)) (ls := [.f 0, .f4 16, .f 24, .a, .k (C.M .a), .k (B.M (.v (p + j)))]) hp w92 (by decide +kernel) hY rfl (hR1.ret _) hs1 ?_ ?_ ?_ ?_
      · simp only [rsAn, rsQ, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h2, hF.q, and_true, true_and]; and_intros <;> first | exact h1 | exact h4 | exact hpj | omega | trivial | (left; trivial) | (right; trivial)
      · simp [rsAn, rsQ, ApAll, ApOne, Loc.Apart]
      · simp only [rsAn, rsQ, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
        with_reducible and_intros
        all_goals cells [Abs.ret, Ctx.addr, oi_zero, pv.rsp, cax, h2]
        all_goals first | done | with_reducible rfl | adi
      · refine ⟨?_, ?_, trivial⟩
        all_goals
          intro st2 hR2 hc2 hs2
          cells [Abs.ret, pv.hK _ h4, h.hK _ hpj, pv.hK _ hpj] at hc2
          generalize hD : Cells.next _ _ _ = D at hR2
          have dM : ∀ x, D.M x = C.M x := fun x ↦ by rw [← hD]; states; cells [Abs.ret]
          have pd : PV Z K D p l (e - 1) j (B.M (.v (p + j))) := by
            refine ⟨l33, ln, hN, hNB, fun i hi ↦ by rw [dM]; exact pv.hP i hi, fun x hx ↦ (dM _).trans (pv.hK x hx), by rw [seg_congr fun i _ ↦ dM _]; exact pv.hst, (dM _).trans pv.hg, ?_, ?_, ?_, ?_, (dM _).trans pv.f8, by simp only [dM]; exact pv.anc, jl, (dM _).trans pv.hj, ?_, (dM _).trans pv.f32, (dM _).trans pv.f40, by rw [dM]; exact pv.f16⟩
            all_goals rw [← hD]; states; cells [Abs.ret, pv.rsp, pv.rbx, pv.r12, pv.r13, pv.rbp]
          have dch : Ch Z B D p l := cch.trans ⟨by rw [seg_congr fun i _ ↦ dM _], fun x _ _ _ _ _ ↦ dM x⟩
        · exact c2 D st2 _ pd (fun i hi ↦ Nat.le_trans (Nat.le_of_not_lt hc2) (by rw [dM]; exact h5 i hi)) dch (fun i ↦ (dM _).trans (cv i)) hR2 hs2
        · exact c1 D st2 _ pd (by rw [← hD]; states; cells [Abs.ret, cax]) dch (fun i ↦ (dM _).trans (cv i)) hR2 hs2

set_option maxHeartbeats 4000000 in
/-- **The partition by keys below the pivot's** (97 to 251). -/
theorem less_part (hp : Placed code k) (hb : Body rt S 96 Z R m) (hF : QF Z) (hcp : MemcpySpec rt Sc) (hS : Sc + 96 ≤ S) (h : PV Z K B p l e j P0) (hax : B.r .rax = P0) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Host.addrOf (k + 97))
    (cont : ∀ U st' a, PR Z B U p l a (fun x ↦ decide ((K x).toNat < (K P0).toNat)) → U.r .r14 = BitVec.ofNat 64 a → U.r .rsi = BitVec.ofNat 64 (l - a) → (∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .rbp], U.r r = B.r r) → Rel Z U m st'.data → st'.pc = Host.addrOf (k + 251) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hN := h.hN; have hNB := h.hNB; have l33 := h.l33; have ln := h.ln; have jl := h.jl
  have hY := hb.base.ok
  have hbs := hY.bs
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.f 0, .f4 16, .f 24]) hp w97 (by decide +kernel) hY rfl (hR.ret _) hpc (rsQ_ok hF) rsQ_ap (rsQ_al (A := B.ret (k + 0)) h.rsp) ?_
  refine ⟨?_, ?_, trivial⟩
  all_goals
    intro st1 hR1 hc1 hs1
    cells [Abs.ret, h.f8, h.r13, BitVec.toNat_ofNat] at hc1
  · omega
  · generalize hC : Cells.next _ _ _ = C at hR1
    have cM : ∀ x, C.M x = B.M x := fun x ↦ by rw [← hC]; states; cells [Abs.ret]
    obtain ⟨L, hL⟩ : ∃ L : Nat → Bool, L = fun i ↦ decide ((K (B.M (.v (p + i)))).toNat < (K P0).toNat) := ⟨_, rfl⟩
    have re : Less.RE Z K L C P0 p l j := by
      refine ⟨hN, by omega, (cM _).trans h.hj, jl, fun i hi ↦ by rw [cM]; exact h.hP i hi, fun x hx ↦ (cM _).trans (h.hK x hx), fun i ↦ by rw [hL, cM], ?_, ?_, by rw [← hC]; states; cells [Abs.ret, hax]⟩
      · rw [← hC]; states; cells [Abs.ret, h.r12]
      · rw [← hC]; states; cells [Abs.ret, h.rbx]
    have c13 : C.r .r13 = BitVec.ofNat 64 l := by rw [← hC]; states; cells [Abs.ret, h.r13]
    have rs : Less.RS Z L C C p l j 0 := by
      refine ⟨⟨fun t ht ↦ absurd ht (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
      · rw [← hC]; states; cells [Abs.ret, h.r12]
      · rw [← hC]; states; cells [Abs.ret, h.rbx, h.r13]; adi
      · rw [← hC]; states; cells [Abs.ret]; rfl
      · rw [← hC]; states; cells [Abs.ret, h.rbp]
    refine Less.part hp hY re (h.hj ▸ h.hP j jl) (by omega) c13 rs hR1 hs1 fun W st2 w hR2 hpc2 ↦ ?_
    have wsp : W.r .rsp = Z.fb + 8#64 := (w.regs _ (by simp [Less.keep])).trans (by rw [← hC]; states; cells [Abs.ret, h.rsp])
    have w12 := (w.regs .r12 (by simp [Less.keep])).trans re.r12
    have wbx := (w.regs .rbx (by simp [Less.keep])).trans re.rbx
    have w13 := (w.regs .r13 (by simp [Less.keep])).trans c13
    have wB : PL L B W p l l := ⟨fun t ht ↦ (w.pt t ht).trans (cM _), fun x hx ↦ (w.o x hx).trans (cM x)⟩
    have wg : W.M .g = (Kraken.label! "memcpy").toBitVec := (w.o _ (by simp)).trans ((cM _).trans h.hg)
    refine go (ri := 179) (A := W.ret (k + 179)) (ls := [.f 0, .f4 16, .f 24, .g]) hp w173 (by decide +kernel) hY rfl (hR2.ret _) hpc2 ?_ ?_ ?_ ?_
    · simp only [rsG, rsQ, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h2, hF.q, and_true, true_and]; and_intros <;> first | omega | trivial | (left; trivial) | (right; trivial)
    · simp [rsG, rsQ, ApAll, ApOne, Loc.Apart]
    · simp only [rsG, rsQ, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
      with_reducible and_intros
      all_goals cells [Abs.ret, Ctx.addr, oi_zero, wsp, hb.base.gotl]
      all_goals first | done | with_reducible rfl | adi
    refine ⟨fun st3 hR3 _ hs3 ↦ ?_, trivial⟩
    have hpc3 : st3.pc = Kraken.label! "memcpy" := by
      have := hs3.1
      cells [Abs.ret, wg] at this
      rw [this]; exact Int64.ofBitVec_toBitVec _
    generalize hG : Cells.next _ _ _ = G at hR3
    have gM : ∀ x, x ≠ .f 0 → G.M x = W.M x := fun x hx ↦ by rw [← hG]; states; cells [Abs.ret, hx]
    have gr : ∀ r ∈ [Reg64.rbx, .r12, .r13], G.r r = match r with | .rbx => Z.b | .r12 => Z.v + BitVec.ofNat 64 (8 * p) | _ => BitVec.ofNat 64 l := fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> (rw [← hG]; states; cells [Abs.ret, wbx, w12, w13])
    have lpl := lp_le (L := L) l
    refine hb.copy hcp hS (by decide) hR3 (by rw [← hG]; states; cells [Abs.ret, wsp]; adz) hpc3 (t := .v p) (s := .b 0) (n := lp L l) (show p + lp L l ≤ Z.N by omega) (show 0 + lp L l ≤ Z.NB by omega) (.inl ⟨_, _, rfl, rfl⟩) (by rw [← hG]; states; cells [Abs.ret, w12]; rfl)
      (by rw [← hG]; states; cells [Abs.ret, wbx]; exact (BitVec.add_zero _).symm) (by rw [← hG]; states; cells [Abs.ret, w.cnt]; adr) fun X st4 hR4 hpc4 xsp xs x2 x3 ↦ ?_
    have al := lp_le (L := L) l
    have ce : BackLess.CE Z X p (lp L l) (l - lp L l) := ⟨by omega, by omega, by omega, (xs .rbx rfl).trans (gr .rbx (by simp)), (xs .r12 rfl).trans (gr .r12 (by simp)), ((xs .r13 rfl).trans (gr .r13 (by simp))).trans (by rw [show lp L l + (l - lp L l) = l by omega]), (xs .r14 rfl).trans (by rw [← hG]; states; cells [Abs.ret, w.cnt])⟩
    have el : lp L l + (l - lp L l) = l := by omega
    have mk : ∀ U : Abs, Bk X U (p + lp L l) (lp L l + (l - lp L l)) (l - lp L l) (l - lp L l) → PR Z B U p l (lp L l) (fun x ↦ decide ((K x).toNat < (K P0).toNat)) := fun U b ↦ by
      rw [el] at b
      obtain ⟨f1, f2⟩ := parts_of (B := B) (W := W) (L := L) (p := p) (l := l) (U := U) (q := fun x ↦ decide ((K x).toNat < (K P0).toNat)) (fun i ↦ by rw [hL]) wB (fun t ht ↦ by
          rw [b.o _ fun t' ht' ↦ by simp only [ne_eq, Loc.v.injEq]; omega]
          have := x2 t ht
          simp only [Loc.add, Nat.zero_add] at this
          rw [this]; exact gM _ (by simp)) fun t ht ↦ by
          rw [b.v t ht, x3 (.b (l - 1 - t)) (show l - 1 - t + 1 ≤ Z.NB by omega) (fun t' _ ↦ by simp [Loc.add]) (by simp) (by simp) (by simp)]; exact gM _ (by simp)
      refine ⟨al, f1, f2, fun x i1 i2 i3 i4 ↦ ?_⟩
      rw [b.o x fun t ht ↦ by rw [Nat.add_assoc]; exact i3 _ (by omega), x3 x i2 (fun t ht ↦ by simp only [Loc.add]; exact (i3 _ (by omega)).symm) i1 (fun i hi e ↦ by subst e; have := i2.2.1; rw [hF.q] at this; omega) fun i hi e ↦ by subst e; have h9 := i2.1; have h10 := i2.2; rw [hF.h2] at h10; omega]
      rw [gM x i1, w.o x fun t _ ↦ i4 t]; exact cM x
    refine BackLess.back hp hY ce hR4 (hpc4.trans hs3.2) fun U st5 b ur u6 hR5 hpc5 ↦ ?_
    refine cont U st5 (lp L l) (mk U b) ((ur .r14 (by simp [BackLess.keep0])).trans ce.cnt) u6 (fun r hr ↦ ?_) hR5 hpc5
    rw [ur r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [BackLess.keep0])]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact xsp.trans h.rsp.symm
    · exact ((xs _ rfl).trans (gr _ (by simp))).trans h.rbx.symm
    · exact ((xs _ rfl).trans (gr _ (by simp))).trans h.r12.symm
    · exact ((xs _ rfl).trans (gr _ (by simp))).trans h.r13.symm
    · refine (xs _ rfl).trans ?_
      rw [← hG]; states; cells [Abs.ret]
      rw [w.regs .rbp (by simp [Less.keep]), ← hC]; states; cells [Abs.ret]

set_option maxHeartbeats 4000000 in
/-- **The partition by keys not above the pivot's** (269 to 427, or to the epilogue). -/
theorem le_part (hp : Placed code k) (hb : Body rt S 96 Z R m) (hF : QF Z) (hcp : MemcpySpec rt Sc) (hS : Sc + 96 ≤ S) (h : PV Z K B p l e j P0) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Host.addrOf (k + 269))
    (c0 : ∀ U st', PR Z B U p l l (fun x ↦ !decide ((K P0).toNat < (K x).toNat)) → U.r .rsp = B.r .rsp → Rel Z U m st'.data → st'.pc = Host.addrOf (k + 689) → Eventually (step1 Host.exe) Q st')
    (cont : ∀ U st' a, a < l → PR Z B U p l a (fun x ↦ !decide ((K P0).toNat < (K x).toNat)) → U.r .r15 = BitVec.ofNat 64 a → U.r .r14 = BitVec.ofNat 64 (l - a) → U.r .r8 = Z.v + BitVec.ofNat 64 (8 * (p + a)) → U.r .rbp = BitVec.ofNat 64 e → (∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13], U.r r = B.r r) → Rel Z U m st'.data → st'.pc = Host.addrOf (k + 427) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hN := h.hN; have hNB := h.hNB; have l33 := h.l33; have ln := h.ln; have jl := h.jl
  have hY := hb.base.ok
  have hbs := hY.bs
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.f 0, .f4 16, .f 24]) hp w269 (by decide +kernel) hY rfl (hR.ret _) hpc (rsQ_ok hF) rsQ_ap (rsQ_al (A := B.ret (k + 0)) h.rsp) ?_
  refine ⟨?_, ?_, trivial⟩
  all_goals
    intro st1 hR1 hc1 hs1
    cells [Abs.ret, h.f8, h.r13, BitVec.toNat_ofNat] at hc1
  · omega
  · generalize hC : Cells.next _ _ _ = C at hR1
    have cM : ∀ x, C.M x = B.M x := fun x ↦ by rw [← hC]; states; cells [Abs.ret]
    obtain ⟨L, hL⟩ : ∃ L : Nat → Bool, L = fun i ↦ !decide ((K P0).toNat < (K (B.M (.v (p + i)))).toNat) := ⟨_, rfl⟩
    have re : Le.RE Z K L C P0 p l j := by
      refine ⟨hN, by omega, (cM _).trans h.hj, jl, fun i hi ↦ by rw [cM]; exact h.hP i hi, fun x hx ↦ (cM _).trans (h.hK x hx), fun i ↦ by rw [hL, cM], ?_, ?_, by rw [← hC]; states; cells [Abs.ret, h.f32, Nat.reduceMul, Nat.reduceAdd]⟩
      · rw [← hC]; states; cells [Abs.ret, h.r12]
      · rw [← hC]; states; cells [Abs.ret, h.rbx]
    have c13 : C.r .r13 = BitVec.ofNat 64 l := by rw [← hC]; states; cells [Abs.ret, h.r13]
    have rs : Le.RS Z L C C p l j 0 := by
      refine ⟨⟨fun t ht ↦ absurd ht (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
      · rw [← hC]; states; cells [Abs.ret, h.r12]
      · rw [← hC]; states; cells [Abs.ret, h.rbx, h.r13]; adi
      · rw [← hC]; states; cells [Abs.ret]; rfl
      · rw [← hC]; states; cells [Abs.ret, h.rbp]
    refine Le.part hp hY re (h.hj ▸ h.hP j jl) (by omega) c13 rs hR1 hs1 fun W st2 w hR2 hpc2 ↦ ?_
    have wsp : W.r .rsp = Z.fb + 8#64 := (w.regs _ (by simp [Le.keep])).trans (by rw [← hC]; states; cells [Abs.ret, h.rsp])
    have w12 := (w.regs .r12 (by simp [Le.keep])).trans re.r12
    have wbx := (w.regs .rbx (by simp [Le.keep])).trans re.rbx
    have w13 := (w.regs .r13 (by simp [Le.keep])).trans c13
    have wB : PL L B W p l l := ⟨fun t ht ↦ (w.pt t ht).trans (cM _), fun x hx ↦ (w.o x hx).trans (cM x)⟩
    have wg : W.M .g = (Kraken.label! "memcpy").toBitVec := (w.o _ (by simp)).trans ((cM _).trans h.hg)
    refine go (ri := 352) (A := W.ret (k + 352)) (ls := [.f 0, .f4 16, .f 24, .g]) hp w346 (by decide +kernel) hY rfl (hR2.ret _) hpc2 ?_ ?_ ?_ ?_
    · simp only [rsG, rsQ, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h2, hF.q, and_true, true_and]; and_intros <;> first | omega | trivial | (left; trivial) | (right; trivial)
    · simp [rsG, rsQ, ApAll, ApOne, Loc.Apart]
    · simp only [rsG, rsQ, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
      with_reducible and_intros
      all_goals cells [Abs.ret, Ctx.addr, oi_zero, wsp, hb.base.gotl]
      all_goals first | done | with_reducible rfl | adi
    refine ⟨fun st3 hR3 _ hs3 ↦ ?_, trivial⟩
    have hpc3 : st3.pc = Kraken.label! "memcpy" := by
      have := hs3.1
      cells [Abs.ret, wg] at this
      rw [this]; exact Int64.ofBitVec_toBitVec _
    generalize hG : Cells.next _ _ _ = G at hR3
    have gM : ∀ x, x ≠ .f 0 → G.M x = W.M x := fun x hx ↦ by rw [← hG]; states; cells [Abs.ret, hx]
    have gr : ∀ r ∈ [Reg64.rbx, .r12, .r13], G.r r = match r with | .rbx => Z.b | .r12 => Z.v + BitVec.ofNat 64 (8 * p) | _ => BitVec.ofNat 64 l := fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> (rw [← hG]; states; cells [Abs.ret, wbx, w12, w13])
    have lpl := lp_le (L := L) l
    refine hb.copy hcp hS (by decide) hR3 (by rw [← hG]; states; cells [Abs.ret, wsp]; adz) hpc3 (t := .v p) (s := .b 0) (n := lp L l) (show p + lp L l ≤ Z.N by omega) (show 0 + lp L l ≤ Z.NB by omega) (.inl ⟨_, _, rfl, rfl⟩) (by rw [← hG]; states; cells [Abs.ret, w12]; rfl)
      (by rw [← hG]; states; cells [Abs.ret, wbx]; exact (BitVec.add_zero _).symm) (by rw [← hG]; states; cells [Abs.ret, w.cnt]; adr) fun X st4 hR4 hpc4 xsp xs x2 x3 ↦ ?_
    have al := lp_le (L := L) l
    have ce : BackLe.CE Z X p (lp L l) (l - lp L l) := ⟨by omega, by omega, by omega, (xs .rbx rfl).trans (gr .rbx (by simp)), (xs .r12 rfl).trans (gr .r12 (by simp)), ((xs .r13 rfl).trans (gr .r13 (by simp))).trans (by rw [show lp L l + (l - lp L l) = l by omega]), (xs .r15 rfl).trans (by rw [← hG]; states; cells [Abs.ret, w.cnt])⟩
    have el : lp L l + (l - lp L l) = l := by omega
    have mk : ∀ U : Abs, Bk X U (p + lp L l) (lp L l + (l - lp L l)) (l - lp L l) (l - lp L l) → PR Z B U p l (lp L l) (fun x ↦ !decide ((K P0).toNat < (K x).toNat)) := fun U b ↦ by
      rw [el] at b
      obtain ⟨f1, f2⟩ := parts_of (B := B) (W := W) (L := L) (p := p) (l := l) (U := U) (q := fun x ↦ !decide ((K P0).toNat < (K x).toNat)) (fun i ↦ by rw [hL]) wB (fun t ht ↦ by
          rw [b.o _ fun t' ht' ↦ by simp only [ne_eq, Loc.v.injEq]; omega]
          have := x2 t ht
          simp only [Loc.add, Nat.zero_add] at this
          rw [this]; exact gM _ (by simp)) fun t ht ↦ by
          rw [b.v t ht, x3 (.b (l - 1 - t)) (show l - 1 - t + 1 ≤ Z.NB by omega) (fun t' _ ↦ by simp [Loc.add]) (by simp) (by simp) (by simp)]; exact gM _ (by simp)
      refine ⟨al, f1, f2, fun x i1 i2 i3 i4 ↦ ?_⟩
      rw [b.o x fun t ht ↦ by rw [Nat.add_assoc]; exact i3 _ (by omega), x3 x i2 (fun t ht ↦ by simp only [Loc.add]; exact (i3 _ (by omega)).symm) i1 (fun i hi e ↦ by subst e; have := i2.2.1; rw [hF.q] at this; omega) fun i hi e ↦ by subst e; have h9 := i2.1; have h10 := i2.2; rw [hF.h2] at h10; omega]
      rw [gM x i1, w.o x fun t _ ↦ i4 t]; exact cM x
    have xf : X.M (.f4 16) = B.M (.f4 16) := by
      rw [x3 (.f4 16) ⟨rfl, hF.q.symm, by rw [hF.q, hF.F]; decide, .inr (by rw [hF.h2, hF.q]; decide)⟩ (fun t _ ↦ by simp [Loc.add]) (by simp) (fun i hi ↦ by simp only [ne_eq, Loc.f4.injEq]; omega) (by simp), gM _ (by simp), w.o _ (by simp)]; exact cM _
    have fr : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13], X.r r = B.r r := fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact xsp.trans h.rsp.symm
      · exact ((xs _ rfl).trans (gr _ (by simp))).trans h.rbx.symm
      · exact ((xs _ rfl).trans (gr _ (by simp))).trans h.r12.symm
      · exact ((xs _ rfl).trans (gr _ (by simp))).trans h.r13.symm
    refine BackLe.back hp hY ce hF.F hF.h2 hF.q xsp hR4 (hpc4.trans hs3.2) (fun U st5 r0 uM usp hR5 hpc5 ↦ ?_) fun U st5 r0 b ur u14 u8 ubp hR5 hpc5 ↦ ?_
    · have e0 : lp L l = l := by omega
      have pr := mk U ⟨fun t ht ↦ by omega, fun x _ ↦ uM x⟩
      rw [e0] at pr
      exact c0 U st5 pr (usp.trans (xsp.trans h.rsp.symm)) hR5 hpc5
    · refine cont U st5 (lp L l) (by omega) (mk U b) ((ur .r15 (by simp)).trans ce.cnt) u14 u8 (ubp.trans (by rw [xf]; exact h.f16)) (fun r hr ↦ ?_) hR5 hpc5
      rw [ur r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp)]; exact fr r hr

end

#guard_axioms less_part
#guard_axioms le_part

end ProverAsm.Bus.X64.Sort.QsB
