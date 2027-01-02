module

public import ProverAsm.Bus.X64.Sort.QsB.State
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`: the pivot

`pivot`: from the loop's head (45) with a limit above `0` to the head of one of the two partitions: by keys below the pivot's (97), or, when no key is below it, by keys not above it (269). `no_limit`: with the limit `0`, `drift::sort` sorts the words.
-/

namespace ProverAsm.Bus.X64.Sort.QsB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB ProverAsm.Bus.X64.Sort.DriftB ProverAsm.Bus.X64.Sort.Med3B
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

@[expose] public section

/-- The frame in the loop: its first two words, the four bytes of the limit, the next three words. -/
def rsQ : List Rg := [{ c := 2, al := [(.reg .rsp, 8), (.bin .sub .W64 (.reg .rsp) (.lit 8), 0)] }, { s := 4, al := [(.bin .add .W64 (.reg .rsp) (.lit 8), 0)] }, { c := 3, al := [(.bin .add .W64 (.reg .rsp) (.lit 16), 0), (.bin .add .W64 (.reg .rsp) (.lit 24), 8), (.bin .add .W64 (.reg .rsp) (.lit 32), 16)] }]
def rs3 : List Rg := rsQ ++ [{ ro := true, al := [((.reg .r12), 0)] }, { ro := true, al := [((.bin .add .W64 (.reg .r12) (.bin .shl .W64 (.bin .shr .W64 (.reg .r13) (.lit 3)) (.lit 5))), 0)] }, { ro := true, al := [((.bin .add .W64 (.load 3 0 8) (.lit 32)), 0)] }, { ro := true, al := [((.bin .add .W64 (.load 4 0 8) (.lit 32)), 0)] }, { ro := true, al := [((.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .shr .W64 (.reg .r13) (.lit 3)) (.lit 56))), 0)] }, { ro := true, al := [((.bin .add .W64 (.load 7 0 8) (.lit 32)), 0)] }]
def rsPv : List Rg := rsQ ++ [{ ro := true, al := [(.reg .rax, 0)] }]
def rsAn : List Rg := rsQ ++ [{ ro := true, al := [((.load 2 0 8), 0)] }, { ro := true, al := [((.bin .add .W64 (.load 3 0 8) (.lit 32)), 0)] }, { ro := true, al := [((.bin .add .W64 (.reg .rax) (.lit 32)), 0)] }]

/-- **The pivot `P0`**, word `j`, is chosen (97 and 269); `e` is the limit that is left. -/
structure PV [Kraken.Labels] (Z : Ctx) (K : BitVec 64 → BitVec 64) (B : Abs) (p l e j : Nat) (P0 : BitVec 64) : Prop where
  l33 : 33 ≤ l
  ln : l ≤ 256
  hN : p + l ≤ Z.N
  hNB : l + 16 ≤ Z.NB
  hP : ∀ i < l, B.M (.v (p + i)) ∈ Z.P
  hK : ∀ x ∈ Z.P, B.M (.k x) = K x
  hst : Stb K (seg B.M .v p l)
  hg : B.M .g = (Kraken.label! "memcpy").toBitVec
  rsp : B.r .rsp = Z.fb + 8#64
  rbx : B.r .rbx = Z.b
  r12 : B.r .r12 = Z.v + BitVec.ofNat 64 (8 * p)
  r13 : B.r .r13 = BitVec.ofNat 64 l
  f8 : B.M (.f 8) = BitVec.ofNat 64 Z.NB
  anc : B.M (.f 24) = 0#64 ∨ Z.hasAn = true ∧ B.M (.f 24) = Z.an ∧ Z.an ≠ 0#64 ∧ B.M .a ∈ Z.P ∧ ∀ i < l, (K (B.M .a)).toNat ≤ (K (B.M (.v (p + i)))).toNat
  jl : j < l
  hj : B.M (.v (p + j)) = P0
  rbp : B.r .rbp = BitVec.ofNat 64 j
  f32 : B.M (.f 32) = BitVec.ofNat 64 (8 * j)
  f40 : B.M (.f 40) = P0
  f16 : Sym.bytesOf (B.M (.f4 16)) 0 4 = BitVec.ofNat 64 e

end

public section

sym_walk w45 := run code jumpTargets [437, 81] 45 (S0 rs3)
sym_walk w437 := run code jumpTargets [] 437 (S0 rsQ)
sym_walk w445 := run code jumpTargets [689] 445 (S0 [])

variable [Host] {rt : Runtime} {k S Sc : Nat} {Z : Ctx} {K : BitVec 64 → BitVec 64} {A B C D : Abs} {m : MachineData} {R : BitVec 64} {p l e j : Nat} {P0 : BitVec 64} {Q : MachineState → Prop}

/-- The frame of `quicksort` in its loop. -/
structure QF (Z : Ctx) : Prop where
  F : Z.F = 104
  h2 : Z.h2 = 0
  q : Z.q = 16

omit [Host] in
theorem rsQ_ok (hF : QF Z) : OkAll Z [.f 0, .f4 16, .f 24] rsQ := by
  simp only [rsQ, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h2, hF.q, and_true, true_and]; and_intros <;> first | omega | trivial | (left; trivial) | (right; trivial)
omit [Host] in
theorem rsQ_ap : ApAll [.f 0, .f4 16, .f 24] rsQ := by simp [rsQ, ApAll, ApOne, Loc.Apart]
theorem rsQ_al {ls : List Loc} (hsp : A.r .rsp = Z.fb + 8#64) : AlAll Z A ls [.f 0, .f4 16, .f 24] rsQ := by
  simp only [rsQ, AlAll, AlOne, and_true]
  with_reducible and_intros
  all_goals cells [Ctx.addr, hsp]
  all_goals adi

omit [Host] in
/-- A word of the frame is a cell. -/
theorem qw_ok (hF : QF Z) {o : Nat} (h8 : o % 8 = 0) (hi : o ≤ 8 ∨ 24 ≤ o ∧ o ≤ 96) : Z.OkR (.f o) 1 := by simp only [Ctx.OkR, hF.F, hF.h2, hF.q]; omega

/-- **The same at another state** with these cells and registers. -/
theorem LS.of (h : LS Z K B p l e) (hM : ∀ x, x ≠ .f 0 → Z.OkR x 1 → (∀ i, x ≠ .b i) → C.M x = B.M x) (hF : QF Z) (hr : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .rbp], C.r r = B.r r) : LS Z K C p l e := by
  have hN := h.hN
  have cv : ∀ i < l, C.M (.v (p + i)) = B.M (.v (p + i)) := fun i hi ↦ hM _ (by simp) (show p + i + 1 ≤ Z.N by omega) (by simp)
  have wf : ∀ o, o % 8 = 0 → 0 < o → o ≤ 8 ∨ 24 ≤ o ∧ o ≤ 96 → C.M (.f o) = B.M (.f o) := fun o h1 h2 h3 ↦ hM _ (by simp only [ne_eq, Loc.f.injEq]; omega) (qw_ok hF h1 h3) (by simp)
  refine ⟨h.l33, h.ln, h.hN, h.hNB, fun i hi ↦ by rw [cv i hi]; exact h.hP i hi, fun x hx ↦ (hM (.k x) (by simp) ⟨rfl, hx⟩ (by simp)).trans (h.hK x hx), by rw [seg_congr cv]; exact h.hst, (hM .g (by simp) rfl (by simp)).trans h.hg, (hr _ (by simp)).trans h.rsp, (hr _ (by simp)).trans h.rbx, (hr _ (by simp)).trans h.r12,
    (hr _ (by simp)).trans h.r13, (hr _ (by simp)).trans h.rbp, (wf 8 rfl (by decide) (by decide)).trans h.f8, ?_⟩
  rw [wf 24 rfl (by decide) (by decide)]
  rcases h.anc with h1 | ⟨h1, h2, h3, h4, h5⟩
  · exact .inl h1
  · have ea := hM .a (by simp) ⟨rfl, h1⟩ (by simp)
    exact .inr ⟨h1, h2, h3, by rw [ea]; exact h4, fun i hi ↦ by rw [ea, cv i hi]; exact h5 i hi⟩

set_option maxHeartbeats 2000000 in
/-- **With the limit `0`** (437), `drift::sort` sorts the words. -/
theorem no_limit (hp : Placed code k) (hb : Body rt S 96 Z R m) (hF : QF Z) (hd : DrAt rt Sc true) (hS : Sc + 96 ≤ S) (h : LS Z K B p l e) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Host.addrOf (k + 437))
    (cont : ∀ D st', Rel Z D m st'.data → st'.pc = Host.addrOf (k + 689) → Ch Z B D p l → Srt K (seg D.M .v p l) → D.r .rsp = B.r .rsp → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hN := h.hN; have hNB := h.hNB; have l33 := h.l33; have ln := h.ln
  have hY := hb.base.ok
  refine go (ri := 445) (A := B.ret (k + 445)) (ls := [.f 0, .f4 16, .f 24]) hp w437 (by decide +kernel) hY rfl (hR.ret _) hpc (rsQ_ok hF) rsQ_ap (rsQ_al (A := B.ret (k + 445)) h.rsp) ?_
  refine ⟨fun st1 hR1 _ hs1 ↦ ?_, trivial⟩
  generalize hB : Cells.next _ _ _ = C at hR1
  have cM : ∀ x, x ≠ .f 0 → C.M x = B.M x := fun x hx ↦ by rw [← hB]; states; cells [Abs.ret, hx]
  have cs : seg C.M .v p l = seg B.M .v p l := seg_congr fun i _ ↦ cM _ (by simp)
  refine callD hd hb hS (by decide) (by rw [hF.q]; decide) (.inr hF.h2) hR1 hs1.1 (by rw [← hB]; states; cells [Abs.ret, h.rsp]; adz) ((cM _ (by simp)).trans h.hg) (K := K) (lo := p) (n := l)
    ⟨by omega, ln, hN, hNB, fun i hi ↦ by rw [cM _ (by simp)]; exact h.hP i hi, fun x hx ↦ (cM _ (by simp)).trans (h.hK x hx), by rw [cs]; exact h.hst, by rw [← hB]; states; cells [Abs.ret, h.r12], by rw [← hB]; states; cells [Abs.ret, h.r13], by rw [← hB]; states; cells [Abs.ret, h.rbx], by rw [← hB]; states; cells [Abs.ret, h.f8],
      by rw [← hB]; states; cells [Abs.ret]; decide⟩ fun D st2 hR2 hpc2 d1 d2 sd d4 ↦ ?_
  refine go (ri := 0) (A := D.ret (k + 0)) (ls := []) hp w445 (by decide +kernel) hY rfl (hR2.ret _) (hpc2.trans hs1.2) trivial trivial trivial ?_
  refine ⟨fun st3 hR3 _ hs3 ↦ ?_, trivial⟩
  generalize hG : Cells.next _ _ _ = G at hR3
  have gM : ∀ x, G.M x = D.M x := fun x ↦ by rw [← hG]; states; cells [Abs.ret]
  have gs : seg G.M .v p l = seg D.M .v p l := seg_congr fun i _ ↦ gM _
  refine cont G st3 hR3 hs3 ⟨by rw [gs, ← cs]; exact sd.perm, fun x i1 i2 i3 i4 i5 ↦ ?_⟩ (by rw [gs]; exact sd.srt) (by rw [← hG, h.rsp]; states; cells [Abs.ret, d1])
  rw [gM, ← cM x (i4 0 (by decide))]
  by_cases hv : ∃ i, x = .v i
  · obtain ⟨i, rfl⟩ := hv
    refine sd.out i i1 (Classical.byContradiction fun hc ↦ i2 (i - p) (by omega) (by congr 1; omega))
  · exact d4 x i1 (fun i hi ↦ hv ⟨i, hi⟩) i3 (i4 0 (by decide))

omit [Host] in
/-- The test of the limit. -/
theorem tst32 (he : e ≤ 16) : cop .eq .W32 (bop .and .W32 (BitVec.ofNat 64 e) (BitVec.ofNat 64 e)) 0#64 = decide (e = 0) := by
  have h : ∀ e < 17, cop .eq .W32 (bop .and .W32 (BitVec.ofNat 64 e) (BitVec.ofNat 64 e)) 0#64 = decide (e = 0) := by decide
  exact h e (by omega)

set_option maxHeartbeats 4000000 in
/-- **The pivot's place** (45 to 81): a word of the part. -/
theorem choose (hp : Placed code k) (hb : Body rt S 96 Z R m) (hF : QF Z) (hm : MedAt rt Sc (8 ^ 2)) (hS : Sc + 96 ≤ S) (he : e ≤ 16) (h : LS Z K B p l e) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Host.addrOf (k + 45))
    (c0 : ∀ C st', e = 0 → LS Z K C p l e → (∀ x, x ≠ .f 0 → Z.OkR x 1 → (∀ i, x ≠ .b i) → C.M x = B.M x) → C.r .rsp = B.r .rsp → Rel Z C m st'.data → st'.pc = Host.addrOf (k + 437) → Eventually (step1 Host.exe) Q st')
    (cont : ∀ C st' j, 0 < e → j < l → LS Z K C p l e → C.r .rax = Z.v + BitVec.ofNat 64 (8 * (p + j)) → (∀ x, x ≠ .f 0 → Z.OkR x 1 → (∀ i, x ≠ .b i) → C.M x = B.M x) → C.r .rsp = B.r .rsp → Rel Z C m st'.data → st'.pc = Host.addrOf (k + 81) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hN := h.hN; have hNB := h.hNB; have l33 := h.l33; have ln := h.ln
  have hY := hb.base.ok
  have hvs := hY.vs
  obtain ⟨L, eL⟩ : ∃ L, l / 8 = L := ⟨_, rfl⟩
  have sL : bop .shr .W64 (BitVec.ofNat 64 l) 3#64 = BitVec.ofNat 64 L := (shr_nat (j := 3) (by omega) (by decide)).trans (congrArg _ eL)
  have s5 : ∀ x : BitVec 64, bop .shl .W64 x 5#64 = x * 32#64 := fun x ↦ shl_mul x (j := 5) (by decide)
  have pa := h.hP 0 (by omega); have pb := h.hP (4 * L) (by omega); have pc := h.hP (7 * L) (by omega)
  refine go (ri := 81) (A := B.ret (k + 81)) (ls := [.f 0, .f4 16, .f 24, .v (p + 0), .v (p + 4 * L), .k (B.M (.v (p + 0))), .k (B.M (.v (p + 4 * L))), .v (p + 7 * L), .k (B.M (.v (p + 7 * L)))]) hp w45 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rs3, rsQ, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h2, hF.q, and_true, true_and]; and_intros <;> first | exact pa | exact pb | exact pc | omega | trivial | (left; trivial) | (right; trivial)
  · simp [rs3, rsQ, ApAll, ApOne, Loc.Apart]
  · simp only [rs3, rsQ, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, Ctx.addr, oi_zero, h.rsp, h.r12, h.r13, sL, s5]
    all_goals first | done | with_reducible rfl | adi
  · refine ⟨?_, ?_, ?_, trivial⟩
    all_goals
      intro st1 hR1 hc1 hs1
      cells [Abs.ret, h.rbp, h.r13, tst32 he, BitVec.toNat_ofNat] at hc1
      generalize hC : Cells.next _ _ _ = C at hR1
      have cM : ∀ x, x ≠ .f 0 → C.M x = B.M x := fun x hx ↦ by rw [← hC]; states; cells [Abs.ret, hx]
    · exact c0 C st1 hc1 (h.of (fun x h1 _ _ ↦ cM x h1) hF fun r hr ↦ by rw [← hC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])) (fun x h1 _ _ ↦ cM x h1) (by rw [← hC]; states; cells [Abs.ret]) hR1 hs1
    · refine callM (lo := p) (hi := p + l) (a := p) (b := p + 4 * L) (c := p + 7 * L) (n := L) hm hb hS (by decide) (by rw [hF.q]; decide) hF.h2 hR1 hs1.1 (by rw [← hC]; states; cells [Abs.ret, h.rsp]; adz) ((cM _ (by simp)).trans h.hg) (by omega)
        ⟨by omega, by omega, by omega, hN, fun i i1 i2 ↦ by rw [cM _ (by simp), show i = p + (i - p) by omega]; exact h.hP _ (by omega), by rw [← hC]; states; cells [Abs.ret, h.r12], by rw [← hC]; states; cells [Abs.ret, h.r12, h.r13, sL, s5]; adi, by rw [← hC]; states; cells [Abs.ret, h.r12, h.r13, sL]; adi, by rw [← hC]; states; cells [Abs.ret, h.r13, sL]⟩
        fun D st2 r hR2 hpc2 d1 d2 r1 r2 d3 d4 d5 ↦ ?_
      have dM : ∀ x, x ≠ .f 0 → Z.OkR x 1 → (∀ i, x ≠ .b i) → D.M x = B.M x := fun x h1 h2 h3 ↦ by
        rw [← cM x h1]
        by_cases hv : ∃ i, x = .v i
        · obtain ⟨i, rfl⟩ := hv; exact d4 i h2
        · exact d5 x h2 (fun i hi ↦ hv ⟨i, hi⟩) h3 h1
      refine cont D st2 (r - p) (by omega) (by omega) (h.of dM hF fun r hr ↦ ?_) (by rw [d3, show p + (r - p) = r by omega]) dM (d1.trans h.rsp.symm) hR2 (hpc2.trans hs1.2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact d1.trans h.rsp.symm
      all_goals exact (d2 _ rfl).trans (by rw [← hC]; states; cells [Abs.ret])
    · have rx : ∃ j < l, C.r .rax = Z.v + BitVec.ofNat 64 (8 * (p + j)) := by
        have x0 : Z.v + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 L * 32#64 = Z.v + BitVec.ofNat 64 (8 * (p + 4 * L)) := by adi
        have x1 : Z.v + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 L * 56#64 = Z.v + BitVec.ofNat 64 (8 * (p + 7 * L)) := by adi
        rw [← hC]; states; cells [Abs.ret, h.r12, h.r13, sL, s5, x0, x1]
        repeat' split
        all_goals first | exact ⟨0, by omega, rfl⟩ | exact ⟨4 * L, by omega, rfl⟩ | exact ⟨7 * L, by omega, rfl⟩
      obtain ⟨j, j1, j2⟩ := rx
      exact cont C st1 j (by omega) j1 (h.of (fun x h1 _ _ ↦ cM x h1) hF fun r hr ↦ by rw [← hC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])) j2 (fun x h1 _ _ ↦ cM x h1) (by rw [← hC]; states; cells [Abs.ret]) hR1 hs1

end

end ProverAsm.Bus.X64.Sort.QsB
