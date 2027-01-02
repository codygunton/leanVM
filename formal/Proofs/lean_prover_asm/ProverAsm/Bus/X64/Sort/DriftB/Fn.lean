module

public import ProverAsm.Bus.X64.Sort.DriftB.Find
public import ProverAsm.Bus.X64.Sort.Cells.Div
public import Elf.X64.Sym.Cfg.Div
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import ProverAsm.Bus.X64.Sort.DriftB.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure04
import ProverAsm.Heavy

/-!
# `drift::sort<&LeafBlock>`

`drift_fn`: from 21 to 256 words of the slice, a stable list, come sorted. In the eager mode it needs `quicksort` on at most 32 words only. Its last call of `quicksort`, of one unsorted run of all words, is a jump (`FnPre.tail`).
-/

namespace ProverAsm.Bus.X64.Sort.Cells

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {S F Sc : Nat} {Y : Ctx} {A B : Abs} {m : MachineData}

/-- Less stack is enough. -/
theorem FnPre.mono (h : FnPre rt S Y A m) (hS : Sc ≤ S) : FnPre rt Sc Y A m :=
  ⟨⟨h.base.ok, h.base.hi, by have := h.base.room; omega, h.base.stack, h.base.align, h.base.data, h.base.gotl⟩, h.rel, h.fr, h.got⟩

set_option maxHeartbeats 1000000 in
/-- **A jump to another function of the family** at the end of this one, RSP and the callee-saved registers as at the entry. -/
theorem FnPre.tail (h : FnPre rt S Y A m) (hF : F ≤ S) {h1 h2 q : Nat} (hok : (Y.frame (A.r .rsp) F h1 h2 q).OkR (.f F) 1) {st : MachineState} (hR : Rel (Y.frame (A.r .rsp) F h1 h2 q) B m st.data) (hret : Int64.ofBitVec (B.M (.f F)) = retOf m)
    (hsp : B.r .rsp = A.r .rsp) (hsv : ∀ r, calleeSaved r = true → B.r r = A.r r) (hg : B.M .g = (Kraken.label! "memcpy").toBitVec) :
    ∃ C, FnPre rt S Y C st.data ∧ (∀ r, C.r r = B.r r) ∧ (∀ i < Y.N, C.M (.v i) = B.M (.v i)) ∧ (∀ p ∈ Y.P, C.M (.k p) = B.M (.k p)) ∧ ∀ A' st', FnPost Y C A' st.data st' → FnPost Y A A' m st' := by
  have b := h.base
  have hw := b.ok.hw
  have hhi := b.hi
  have room := b.room
  obtain ⟨C, e1, e2, e3⟩ := Rel.make (Y := Y) (m0 := st.data) hR.df (fun _ _ ↦ rfl) (fun _ h ↦ h) fun l hl i hi ↦ hR.kept _ (by rw [h.rel.mem l hl i hi]; rfl)
  have cr : ∀ r, C.r r = B.r r := fun r ↦ (e2 r).trans (hR.regs r)
  have csp : C.r .rsp = A.r .rsp := (cr _).trans hsp
  have same : SameOutside m.dmem st.data.dmem Y.W := fun p hp ↦ hR.same p fun hW ↦ hp ((frame_W b.hi p).mp hW)
  have dsp : rspOf st.data = A.r .rsp := (hR.regs .rsp).trans hsp
  have hretd : retOf st.data = retOf m := by
    have e : (Y.frame (A.r .rsp) F h1 h2 q).addr (.f F) = A.r .rsp := BitVec.sub_add_cancel _ _
    rw [ret_eq fun i hi ↦ ?_, dsp, ← hret, ← hR.word_eq hok rfl, e]
    rw [dsp]
    have e9 : (A.r .rsp + BitVec.ofNat 64 i).toNat = (A.r .rsp).toNat + i := toNat_add_ofNat _ _ (by omega)
    exact hR.kept _ (b.stack _ (by omega) (by omega))
  refine ⟨C, ⟨⟨b.ok, by rw [csp]; exact b.hi, by rw [csp]; exact b.room, fun p h1 h2 ↦ hR.kept p (b.stack p h1 h2), by rw [csp]; exact b.align, fun p x hx ↦ ?_, b.gotl⟩, e1, by rw [csp]; exact h.fr, ?_⟩, cr, fun i hi ↦ ?_, fun p hp ↦ ?_, fun A' st' p ↦ ⟨⟨p.rel.regs, p.rel.mem, p.rel.df, fun x hx ↦ ?_, fun x hx ↦ p.rel.kept x (hR.kept x hx)⟩, p.pc.trans hretd, ?_, fun r hr ↦ ?_⟩⟩
  · have := b.data p x hx
    exact ⟨(same p this.2).trans this.1, this.2⟩
  · rw [e3 _ rfl, ← hg, ← hR.word_eq (l := .g) rfl rfl]; rfl
  · rw [e3 _ rfl, ← hR.word_eq (l := .v i) hi rfl]; rfl
  · rw [e3 _ rfl, ← hR.word_eq (l := .k p) ⟨rfl, hp⟩ rfl]; rfl
  · exact (p.rel.same x hx).trans (same x hx)
  · rw [p.rsp, csp]
  · rw [p.saved r hr, cr, hsv r hr]

end

end ProverAsm.Bus.X64.Sort.Cells

namespace ProverAsm.Bus.X64.Sort.DriftB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure04

public section

sym_walk w0 := run code jumpTargets [19, 23] 0 (S0 rsN)
sym_walk w20 := run code jumpTargets [64] 20 (S0 rsL)
sym_walk w64 := run code jumpTargets [73, 101, 261, 408] 64 (S0 rsL)
sym_walk w419 := run code jumpTargets [] 419 (S0 (rsL ++ rsX))

variable [Host] {rt : Runtime} {k S Sc : Nat} {Y Z : Ctx} {K : BitVec 64 → BitVec 64} {E : Bool} {A0 A B D : Abs} {m : MachineData} {R : BitVec 64} {lo n g s q c l : Nat} {Q : MachineState → Prop}

set_option maxHeartbeats 2000000 in
/-- **The outer loop** (64), to one run of all words. -/
theorem outer_loop (e : Env0 rt k S Sc Z R m E lo n g) (hE : cop .eq .W8 (Sym.bytesOf (A0.M (.f4 76)) 0 1) 0#64 = !E) (hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P)
    (cont : ∀ c' B st', FS Z K E A0 B lo n g c' → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 419) → Eventually (step1 Host.exe) Q st') :
    ∀ u s q c A st, u = n - q → SS Z K E A0 A lo n g s q c → Rel Z A m st.data → st.pc = Host.addrOf (k + 64) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro s q c A st hu h hR hpc
  have hF := e.hF; have hN := e.hN; have hn := e.hn; have qn := h.qn; have g1 := e.g11; have g2 := e.g64; have n21 := e.n21; have sb := h.st.le; have hle := h.le
  have hY := e.hb.base.ok
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80]) e.hp w64 (by decide +kernel) hY rfl (hR.ret _) hpc (rsL_ok hF) rsL_ap (rsL_al (A := A.ret (k + 0)) h.rsp) ?_
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  all_goals
    intro st' hR2 hc2 hs2
    cells [Abs.ret, h.f16, h.f40, h.r13, h.r9, BitVec.toNat_ofNat] at hc2
    generalize hB : Cells.next _ _ _ = B at hR2
  all_goals
    rw [ofN_inj (by omega) (by omega)] at hc2
    have bM : ∀ l, l ≠ .f 8 → l ≠ .f 48 → l ≠ .f 88 → l ≠ .f 120 → l ≠ .f 128 → B.M l = A.M l := fun l h0 h1 h2 h3 h4 ↦ by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, h0, h1, h2, h3, h4]
    have bv : ∀ i, B.M (.v i) = A.M (.v i) := fun i ↦ bM _ (by simp) (by simp) (by simp) (by simp) (by simp)
    have bdb : DB Z K A0 B lo n g := h.toDB.step (fun l h1 _ _ _ ↦ bM l (by rintro rfl; cases h1) (by rintro rfl; cases h1) (by rintro rfl; cases h1) (by rintro rfl; cases h1) (by rintro rfl; cases h1)) hF (by rw [← hB]; states; cells [Abs.ret, h.rsp]) (h.toVIn.same hN fun i _ ↦ bv i)
    have bcu : Cur K E B lo n s q c := ⟨h.run.congr fun i _ _ ↦ bv i, h.le, h.ge, h.st.congr (fun i _ ↦ bM _ (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp only [ne_eq, Loc.f.injEq]; omega)) fun i _ _ ↦ bv i⟩
    have b0 : B.r .rbx = Z.b := by rw [← hB]; states; cells [Abs.ret, h.rbx]
    have b1 : B.r .r11 = BitVec.ofNat 64 Z.NB := by rw [← hB]; states; cells [Abs.ret, h.r11]
    have b2 : B.r .r14 = BitVec.ofNat 64 c := by rw [← hB]; states; cells [Abs.ret, h.r14]
    have b3 : B.r .r9 = BitVec.ofNat 64 s := by rw [← hB]; states; cells [Abs.ret, h.r9]
    have b5 : B.r .r13 = BitVec.ofNat 64 q := by rw [← hB]; states; cells [Abs.ret, h.r13]
    have b8 : B.M (.f 8) = Z.v + BitVec.ofNat 64 (8 * (lo + q)) := by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, h.f24, h.r13]; adi
    have w : Go k Z K E A0 m lo n g q Q := ⟨fun s' q' c' B st' h1 h2 h3 h4 ↦ ih _ (by have := h2.qn; omega) s' q' c' B st' rfl h2 h3 h4, cont⟩
  · obtain rfl : q = n := by omega
    have s1 : 1 ≤ s := by omega
    have bnx : Nxt Z K E B lo q q 1 := ⟨Nat.le_refl _, fun h ↦ absurd h (Nat.lt_irrefl _)⟩
    have hd : Hd Z B lo q q 1 := by
      refine ⟨b8, ?_, fun _ ↦ ?_, ?_, ?_⟩
      all_goals rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, h.f112, h.r13]
      adi
    exact merge_loop e hP (fun C st3 s' c' h1 h2 h3 h4 ↦ after_push e w h2 (by decide) (.inl h1) h3 h4) s B c st' ⟨bdb, hd, bnx, bcu, by omega, b0, b1, b2, b3, by rw [← hB]; states; cells [Abs.ret], b5, fun _ ↦ by rw [← hB]; states; cells [Abs.ret]⟩ hR2 hs2
  · obtain rfl : q = n := by omega
    have s1 : 1 ≤ s := by have := h.s0; omega
    have bnx : Nxt Z K E B lo q q 1 := ⟨Nat.le_refl _, fun h ↦ absurd h (Nat.lt_irrefl _)⟩
    exact after_push e w ⟨bdb, bnx, bcu, fun _ ↦ by omega, b0, b1, b2, b3, by rw [← hB]; states; cells [Abs.ret], b5⟩ (by decide) (.inl s1) hR2 hs2
  all_goals
    have lt : q < n := by omega
    have er : BitVec.ofNat 64 n - BitVec.ofNat 64 q = BitVec.ofNat 64 (n - q) := by adr
    rw [er, BitVec.toNat_ofNat] at hc2
    have h' : SC Z K E A0 B lo n g s q c := { bdb, bcu with qn := h.qn, s0 := h.s0, rbx := b0, r11 := b1, r14 := b2, r9 := b3, r13 := b5, lt := lt, f8 := b8 }
    have bh8 : B.r .r8 = BitVec.ofNat 64 (n - q) := by rw [← hB]; states; cells [Abs.ret, h.f40, h.r13, er]
  · exact find_run e hE hP w h' bh8 (by omega) hR2 hs2
  · exact short_run e hE hP w h' bh8 hR2 hs2

/-- The label of `drift::sort<&LeafBlock>`. -/
@[expose] def driftLabel : Kraken.Label := "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable5drift4sortRNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf9LeafBlockNCINvMNtCsgFX3jaOk65H_5alloc5sliceSBW_11sort_by_keyjNCNCNvBZ_12build_leavess3_0s_0E0EB11_"

/-- **`drift::sort`'s arguments**: `E` the eager mode. -/
structure DArgs (Y : Ctx) (K : BitVec 64 → BitVec 64) (A : Abs) (lo n : Nat) (E : Bool) : Prop where
  n21 : 21 ≤ n
  hn : n ≤ 256
  hv : lo + n ≤ Y.N
  hb : n + 16 ≤ Y.NB
  hP : ∀ i < n, A.M (.v (lo + i)) ∈ Y.P
  hK : ∀ p ∈ Y.P, A.M (.k p) = K p
  hst : Stb K (seg A.M .v lo n)
  rdi : A.r .rdi = Y.v + BitVec.ofNat 64 (8 * lo)
  rsi : A.r .rsi = BitVec.ofNat 64 n
  rdx : A.r .rdx = Y.b
  rcx : A.r .rcx = BitVec.ofNat 64 Y.NB
  eager : cop .eq .W8 (Sym.bytesOf (uop .trunc .W32 (A.r .r8)) 0 1) 0#64 = !E

set_option maxHeartbeats 4000000 in
/-- **`drift::sort` sorts.** -/
theorem drift_fn (hp : Placed code k) (hcp : MemcpySpec rt Sc) (hqe : QsAt rt Sc 32 0) (hqs : E = false → QsAt rt Sc 256 16) (hS : Sc + 784 ≤ S) {st : MachineState} (h : FnPre rt S Y A st.data) (a : DArgs Y K A lo n E) (hpc : st.pc = Kraken.label! driftLabel)
    (cont : ∀ A' st', FnPost Y A A' st.data st' → Sd Y K A A' lo n → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hl : Kraken.label! driftLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  obtain ⟨n21, hn, hN, hNB, hP, hK, hst, rdi, rsi, rdx, rcx, eager⟩ := a
  obtain ⟨hb, B, hR, br, bv, bb, bk, bg, -, bret⟩ := h.body (F := 784) (h1 := 142) (h2 := 208) (q := 76) (by omega) (by decide) (by decide)
  have hY := hb.base.ok
  have hF : DFrame (Y.frame (A.r .rsp) 784 142 208 76) := ⟨rfl, rfl, rfl, rfl⟩
  have efb : (Y.frame (A.r .rsp) 784 142 208 76).fb = A.r .rsp - 784#64 := rfl
  generalize hZ : Y.frame (A.r .rsp) 784 142 208 76 = Z at hb hR hY hF efb
  have ZN : Z.N = Y.N := by rw [← hZ]; rfl
  have ZNB : Z.NB = Y.NB := by rw [← hZ]; rfl
  have ZP : Z.P = Y.P := by rw [← hZ]; rfl
  have Zv : Z.v = Y.v := by rw [← hZ]; rfl
  have Zb : Z.b = Y.b := by rw [← hZ]; rfl
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.f 736, .f 0, .f4 76]) hp w0 (by decide +kernel) hY rfl (hR.ret _) (hpc.trans hl) ?_ ?_ ?_ ?_
  · simp only [rsN, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h1, hF.h2, hF.q, and_true, true_and]; decide
  · simp [rsN, ApAll, ApOne, Loc.Apart]
  · simp only [rsN, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, oi_zero, Ctx.addr, efb, br]
    all_goals adz
  · have big : ∀ n < 257, ¬ bop .shr .W64 (BitVec.ofNat 64 n + BitVec.ofNat 64 4611686018427387903 ||| BitVec.ofNat 64 n) 32#64 = 0#64 := by decide +kernel
    refine ⟨fun st1 hR1 hc1 hs1 ↦ ?_, fun st1 hR1 hc1 hs1 ↦ ?_, trivial⟩
    all_goals cells [Abs.ret, br, rsi] at hc1
    · exact absurd hc1 (big n (by omega))
    generalize hC : Cells.next _ _ _ = C at hR1
    have c1 : C.r .rsi = BitVec.ofNat 64 n := by rw [← hC]; states; cells [Abs.ret, br, rsi]
    have c2 : C.r .rdx = 0#64 := by rw [← hC]; states; cells [Abs.ret]
    have cM : ∀ l, (∀ o < 784, l ≠ .f o) → l ≠ .f4 76 → C.M l = B.M l := fun l h1 h2 ↦ by rw [← hC]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, h1, h2]
    have hp19 : [divDir .W64 .rsi].IsInfixAt Host.prog (k + 19) := NativeRustcX64.Sym.Cfg.placed_infix hp (i := 19) rfl
    obtain ⟨dd, pc⟩ := st1
    obtain rfl : pc = Host.addrOf (k + 19) := hs1
    refine Eventually.bind (step_divq hp19 ((hR1.regs _).trans c2) (by rw [show dd.regs.get64 .rsi = _ from (hR1.regs .rsi).trans c1]; intro e; have := (ofN_inj (by omega) (by decide)).mp e; omega)) fun st2 ⟨hpc2, qq, rm, fl, hd⟩ ↦ ?_
    obtain ⟨D, hR2, dM, dr⟩ : ∃ D : Abs, Rel Z D st.data st2.data ∧ (∀ l, D.M l = C.M l) ∧ ∀ r, r ≠ .rax → r ≠ .rdx → D.r r = C.r r := by
      refine ⟨⟨fun r ↦ st2.data.regs.get64 r, C.M, 0⟩, ⟨fun _ ↦ rfl, fun l hl i hi ↦ by rw [hd]; exact hR1.mem l hl i hi, by rw [hd]; exact hR1.df, by rw [hd]; exact hR1.same, by rw [hd]; exact hR1.kept⟩, fun _ ↦ rfl, fun r h1 h2 ↦ ?_⟩
      show st2.data.regs.get64 r = _
      rw [hd]
      show ((dd.regs.set64 .rax qq).set64 .rdx rm).get64 r = _
      rw [get64_set64_ne _ _ (Ne.symm h2), get64_set64_ne _ _ (Ne.symm h1)]
      exact hR1.regs r
    have dsp : D.r .rsp = Z.fb + 8#64 := by rw [dr _ (by decide) (by decide), ← hC, efb]; states; cells [Abs.ret, br]; adi
    have d24 : D.M (.f 24) = Z.v + BitVec.ofNat 64 (8 * lo) := by rw [dM, ← hC, Zv, ← rdi]; states; cells [Abs.ret, br, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff]
    refine go (ri := 0) (A := D.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80]) hp w20 (by decide +kernel) hY rfl (hR2.ret _) (hpc2.trans (by rw [Nat.add_assoc])) (rsL_ok hF) rsL_ap (rsL_al (A := D.ret (k + 0)) dsp) ?_
    have d1 : D.r .rsi = BitVec.ofNat 64 n := (dr _ (by decide) (by decide)).trans c1
    refine ⟨fun st3 hR3 hc3 hs3 ↦ ?_, fun st3 hR3 hc3 hs3 ↦ ?_, trivial⟩
    all_goals cells [Abs.ret, d1, BitVec.toNat_ofNat] at hc3
    · omega
    generalize hG : Cells.next _ _ _ = G at hR3
    have gM : ∀ l, (∀ o < 136, l ≠ .f o) → G.M l = C.M l := fun l h1 ↦ by rw [← dM, ← hG]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, h1]
    have gB : ∀ l, (∀ o < 784, l ≠ .f o) → l ≠ .f4 76 → G.M l = B.M l := fun l h1 h2 ↦ (gM l fun o ho ↦ h1 o (by omega)).trans (cM l h1 h2)
    have gv : ∀ i < Z.N, G.M (.v i) = A.M (.v i) := fun i hi ↦ (gB _ (by simp) (by simp)).trans (bv i (by omega))
    have gs : seg G.M .v lo n = seg A.M .v lo n := seg_congr fun i hi ↦ gv _ (by omega)
    have sh1 : bop .shr .W64 (BitVec.ofNat 64 n) 1#64 = BitVec.ofNat 64 (n / 2) := shr_nat (j := 1) (by omega) (by decide)
    have e : Env0 rt k S Sc Z (A.r .rsp) st.data E lo n (min (n - n / 2) 64) := ⟨hp, hb, hF, hcp, hS, hqs, hqe, by omega, hn, by omega, n21, by omega, by omega, fun _ _ ↦ trivial⟩
    have db : DB Z K G G lo n (min (n - n / 2) 64) := by
      refine ⟨⟨by rw [gs]; exact hst, List.Perm.refl _, fun _ _ _ ↦ rfl⟩, ?_, (gB _ (by simp) (by simp)).trans (bg.trans h.got), fun p hp ↦ (gB _ (by simp) (by simp)).trans ((bk p (ZP ▸ hp)).trans (hK p (ZP ▸ hp))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ ↦ rfl, rfl⟩
      · rw [← hG]; states; cells [Abs.ret, dsp]
      · rw [← hG]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, d1, sh1]
        rw [show BitVec.ofNat 64 n - BitVec.ofNat 64 (n / 2) = BitVec.ofNat 64 (n - n / 2) by adr]
        simp only [BitVec.toNat_ofNat]
        split <;> (congr 1; omega)
      · rw [← hG]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, d24]
      · rw [← hG]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff]; rw [dr _ (by decide) (by decide), ← hC]; states; cells [Abs.ret, br, rcx, ZNB]
      · rw [← hG]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, d1]
      · rw [← hG]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff]; rw [dr _ (by decide) (by decide), ← hC]; states; cells [Abs.ret, br, rdx, Zb]
      all_goals rw [← hG]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, d24, sub_32]
    have gE : cop .eq .W8 (Sym.bytesOf (G.M (.f4 76)) 0 1) 0#64 = !E := by rw [gM _ (by simp), ← hC]; states; cells [Abs.ret, br]; exact eager
    have gP : ∀ i < n, G.M (.v (lo + i)) ∈ Z.P := fun i hi ↦ by rw [gv _ (by omega), ZP]; exact hP i hi
    have ss : SS Z K E G G lo n (min (n - n / 2) 64) 0 0 1 := by
      refine { db with run := ⟨fun _ ↦ List.Pairwise.nil, fun _ ↦ rfl⟩, le := Nat.le_refl _, ge := .inl ⟨rfl, rfl⟩, st := rfl, qn := Nat.zero_le _, s0 := fun _ ↦ rfl, rbx := ?_, r11 := ?_, r14 := ?_, r9 := ?_, r13 := ?_ }
      · rw [← hG]; states; cells [Abs.ret]; rw [dr _ (by decide) (by decide), ← hC]; states; cells [Abs.ret, br, rdx, Zb]
      · rw [← hG]; states; cells [Abs.ret]; rw [dr _ (by decide) (by decide), ← hC]; states; cells [Abs.ret, br, rcx, ZNB]
      all_goals rw [← hG]; states; cells [Abs.ret]
    have gsv : G.M (.f 736) = A.r .rbx ∧ G.M (.f 744) = A.r .r12 ∧ G.M (.f 752) = A.r .r13 ∧ G.M (.f 760) = A.r .r14 ∧ G.M (.f 768) = A.r .r15 ∧ G.M (.f 776) = A.r .rbp ∧ G.M (.f 784) = B.M (.f 784) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals rw [gM _ (by simp only [ne_eq, Loc.f.injEq]; omega), ← hC]; states; cells [Abs.ret, br, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff]
    refine outer_loop e gE gP (fun c H st4 f hR4 hpc4 ↦ ?_) _ 0 0 1 G st3 rfl ss hR3 hs3
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := gsv
    have sv : ∀ o, 736 ≤ o → o ≤ 784 → o % 8 = 0 → H.M (.f o) = G.M (.f o) := f.sv
    have hs : seg H.M .v lo n = seg H.M .v lo (c / 2) := by rw [f.all]
    have hperm : (seg H.M .v lo n).Perm (seg A.M .v lo n) := by rw [← gs]; exact f.perm
    have hout : ∀ i < Y.N, i < lo ∨ lo + n ≤ i → H.M (.v i) = A.M (.v i) := fun i hi hw ↦ (f.out i (by omega) hw).trans (gv i (by omega))
    have cb : c < 2 ^ 64 := by have := f.all; omega
    refine go (ri := 0) (A := H.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80, .f 736]) hp w419 (by decide +kernel) hY rfl (hR4.ret _) hpc4 ?_ ?_ ?_ ?_
    · simp only [rsL, rsX, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h1, hF.h2, hF.q, and_true, true_and]; decide
    · simp [rsL, rsX, ApAll, ApOne, Loc.Apart]
    · simp only [rsL, rsX, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
      with_reducible and_intros
      all_goals cells [Abs.ret, oi_zero, Ctx.addr, f.rsp]
      all_goals (try rw [BitVec.add_comm 728#64]); adz
    · refine ⟨?_, ?_, trivial⟩
      all_goals
        intro st5 hR5 hc5 hs5
        cells [Abs.ret, f.r14, even8] at hc5
        generalize hJ : Cells.next _ _ _ = J at hR5
        have jM : ∀ l, J.M l = H.M l := fun l ↦ by rw [← hJ]; states; cells [Abs.ret]
        have jsv : ∀ r, calleeSaved r = true → J.r r = A.r r := fun r hr ↦ by
          cases r <;> first | cases hr | skip
          all_goals rw [← hJ]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd]
          · rw [sv 736 (by decide) (by decide) rfl]; exact s1
          · rw [sv 776 (by decide) (by decide) rfl]; exact s6
          · rw [sv 744 (by decide) (by decide) rfl]; exact s2
          · rw [sv 752 (by decide) (by decide) rfl]; exact s3
          · rw [sv 760 (by decide) (by decide) rfl]; exact s4
          · rw [sv 768 (by decide) (by decide) rfl]; exact s5
      · -- one sorted run
        cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd] at hs5
        rw [sv 784 (by decide) (by decide) rfl, s7] at hs5
        subst hZ
        obtain ⟨A', p1, p2, -, -⟩ := h.ret hR5 (hs5.trans bret) (by rw [← hJ]; states; cells [Abs.ret, f.rsp, efb]; rw [BitVec.add_comm 728#64]; adi) jsv
        have ea : ∀ i < Y.N, A'.M (.v i) = H.M (.v i) := fun i hi ↦ (p2 i hi).trans (jM _)
        have es : seg A'.M .v lo n = seg H.M .v lo n := seg_congr fun i hi ↦ ea _ (by omega)
        refine cont A' st5 p1 ⟨by rw [es, hs]; exact f.run.1 (by omega), by rw [es]; exact hperm, fun i hi hw ↦ (ea i hi).trans (hout i hi hw)⟩
      · -- one unsorted run
        have hE : E = false := f.run.lazy (by omega)
        have jP : ∀ i < n, J.M (.v (lo + i)) ∈ Z.P := fun i hi ↦ by rw [jM]; exact f.toDB.inP gP i hi
        have jst : Stb K (seg J.M .v lo n) := by rw [seg_congr fun i _ ↦ jM _]; exact f.stb
        have jk : ∀ p ∈ Z.P, J.M (.k p) = K p := fun p hp ↦ (jM _).trans (f.k p hp)
        have jsp : J.r .rsp = A.r .rsp := by rw [← hJ]; states; cells [Abs.ret, f.rsp, efb]; rw [BitVec.add_comm 728#64]; adz
        have j1 : J.r .rdi = Z.v + BitVec.ofNat 64 (8 * lo) := by rw [← hJ]; states; cells [Abs.ret, f.f24]
        have j2 : J.r .rsi = BitVec.ofNat 64 n := by rw [← hJ]; states; cells [Abs.ret, f.f40]
        have j3 : J.r .rdx = Z.b := by rw [← hJ]; states; cells [Abs.ret, f.rbx]
        have j4 : J.r .rcx = BitVec.ofNat 64 Z.NB := by rw [← hJ]; states; cells [Abs.ret, f.r11]
        have j5 : ∃ e ≤ 16, uop .trunc .W32 (J.r .r8) = BitVec.ofNat 64 e := by rw [← hJ]; states; cells [Abs.ret, f.f40]; exact lim_le (by omega)
        have j6 : J.r .r9 = 0#64 := by rw [← hJ]; states; cells [Abs.ret]
        have jr : Int64.ofBitVec (J.M (.f 784)) = retOf st.data := by rw [jM, sv 784 (by decide) (by decide) rfl, s7]; exact bret
        have jg := (jM .g).trans f.hg
        subst hZ
        obtain ⟨L, q1, q2, q3, q4, q5⟩ := h.tail (F := 784) (by omega) (w_ok hF rfl (by decide)) hR5 jr jsp jsv jg
        have lv : ∀ i < n, L.M (.v (lo + i)) = J.M (.v (lo + i)) := fun i hi ↦ q3 _ (by omega)
        have ls : seg L.M .v lo n = seg J.M .v lo n := seg_congr lv
        refine hqs hE Y L K lo n st5 Q (q1.mono (by omega)) ⟨⟨hn, hn, hN, hNB, fun i hi ↦ by rw [lv i hi]; exact jP i hi, fun p hp ↦ (q4 p hp).trans (jk p hp), by rw [ls]; exact jst, (q2 _).trans j1, (q2 _).trans j2, (q2 _).trans j3, (q2 _).trans j4, by rw [q2]; exact j5⟩, .inl ((q2 _).trans j6)⟩ hs5 fun A' st' p sd ↦ ?_
        refine cont A' st' (q5 A' st' p) ⟨sd.srt, ?_, fun i hi hw ↦ ?_⟩
        · refine sd.perm.trans ?_
          rw [ls, seg_congr fun i _ ↦ jM _]; exact hperm
        · rw [sd.out i hi hw, q3 i hi, jM, hout i hi hw]

end

#guard_axioms drift_fn

end ProverAsm.Bus.X64.Sort.DriftB
