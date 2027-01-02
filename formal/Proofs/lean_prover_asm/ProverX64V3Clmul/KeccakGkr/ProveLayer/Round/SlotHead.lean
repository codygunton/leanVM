module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Slots
import ProverAsm.Heavy

/-!
# The fold's dispatch, from `TOPOLOGY` to the store to `IN_TASK` (x86-64)

`FoldD.slots`: from `7004` over the allocation of the slots and the loops that empty them to `SlotCut` (`7096`), or to the refusal of `posix_memalign`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverAsm.Contract.Prove.Cut (allocOf)
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)

set_option Elab.async false

public section
variable [Host] {k S Sl : Nat} {rt : Runtime} {a : LayerArgs} {i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {tw : TailStateW}
  {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {pw eb sl : BitVec 64} {st s0 : MachineState}

/-- **`posix_memalign` refused** (`7024`): the code goes to the handler of a failed allocation. -/
theorem slots_refused {M : MachineState → Prop} {bl : List Region} (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) {c r : MachineState} (A : AtL k (a.call rt S m0) lines bl sp pf pv σ 7024 r) (hax : (reg r.data .rax).setWidth 32 ≠ 0)
    (hbx : reg r.data .rbx = 128#64) (hc : CallsAt s0 "posix_memalign" r.pc c) (hcr : Reaches c r) (hrsp : rspOf r.data = rspOf c.data + 8#64) (why : Host.refuses) : Goes k s0 M r := fun h0 ↦ by
  refine A.toBase.walkS hp he A.pc 0 (fx := []) (w := []) (r := []) sbRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  have hev : ∀ b, T = toSB b → decide ((reg r.data .rax).setWidth 32 = 0) = !b := by
    rintro b rfl
    have : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg r.data .rax) (reg r.data .rax)) (BitVec.ofNat 64 0)) = b := W.conds (raC, b) (by simp [toSB])
    rw [eax0] at this
    rw [← this, Bool.not_not]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  swap
  · exact absurd (of_decide_eq_true (hev _ rfl)) hax
  refine p1.walkS hp he W.stop 8145 (fx := []) (w := []) (r := []) scRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT s2 W2 p2 L2 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have hrr : Reaches r s2 := W.reach.trans W2.reach
  have hx : reg s2.data .rdi = 128#64 := (W2.regs (.rdi, .reg .rbx) (List.mem_singleton_self _)).trans ((W.regs (.rbx, .reg .rbx) (by simp [toSB, keepRs])).trans hbx)
  refine .done _ ⟨h0.trans hrr, .inr (.inl (.lib (mem_libs slots_site (f := "posix_memalign") (fails := fun v ↦ v.setWidth 32 ≠ 0) rfl) (.inl ⟨W2.stop.1, ?_, why⟩) ?_))⟩
  · rw [hx]; decide
  · exact ⟨c, r, (A.pc ▸ hc : CallsAt s0 "posix_memalign" (Host.addrOf (k + (7023 + 1))) c), hcr, A.pc, hrsp, hax, trivial, hrr⟩

/-- **The slots of the fold's dispatch.** -/
theorem FoldD.slots (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hT : 640 * a.X.T < 2 ^ 63)
    (D : FoldD rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st.data) (hpc : st.pc = Host.addrOf (k + 7004)) :
    Goes k s0 (fun st' ↦ st'.pc = Host.addrOf (k + 7096) ∧ ∃ σ' sl, SlotCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ' pw eb sl st'.data) st := by
  obtain ⟨pe, ef, w1, w2, w3, hsum, hT1⟩ := D.pt.run.disp.pub.topo
  have hsum : a.X.T = pe + ef := hsum
  have hT1 : 1 ≤ a.X.T := hT1
  refine D.pt.walkG hp he hpc 7024 (fx := [.got "posix_memalign"]) (w := []) (r := [(addrOf topologyLabel, 20)]) saRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil)
    (fun b hb ↦ List.mem_singleton.mp hb ▸ D.pt.run.topoReg he D.pt.rsp D.pt.df) .nil (fun _ h ↦ absurd h List.not_mem_nil) ⟨D.regs.1, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial fun T hTm s1 W p1 L1 ↦ ?_
  · show addrOf topologyLabel = Env.base _ 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := addrOf topologyLabel) (n := 20) rfl]
    exact (BitVec.add_zero _).symm
  set env := sE st.data (a.call rt S m0) [.got "posix_memalign"] [] [(addrOf topologyLabel, 20)] (Host.addrOf (k + 7024)).toBitVec with hEnv
  have hb2 : env.base 2 = addrOf topologyLabel := Env.base_eq (n := 20) rfl
  have l0 : (Sym.load 2 0 8).eval env = BitVec.ofNat 64 pe := ProverX64V3Clmul.Trace.eval_load (r := 2) (off := 0) (by rw [hb2, show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _]; exact w1)
  have l1 : (Sym.load 2 8 8).eval env = BitVec.ofNat 64 ef := ProverX64V3Clmul.Trace.eval_load (r := 2) (off := 8) (by rw [hb2]; exact w2)
  have l2 : (Sym.load 2 16 4).eval env = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (r := 2) (off := 16) (by rw [hb2]; exact w3)
  have lT : thW.eval env = BitVec.ofNat 64 a.X.T := by
    show (Sym.load 2 0 8).eval env + (Sym.load 2 8 8).eval env = _
    rw [l0, l1, ← BitVec.ofNat_add, hsum]
  have lB : byW.eval env = BitVec.ofNat 64 (640 * a.X.T) := by
    show BinOp.apply .shl .W64 (thW.eval env) (BitVec.ofNat 64 7) + BinOp.apply .shl .W64 (thW.eval env) (BitVec.ofNat 64 7) * BitVec.ofNat 64 4 = _
    rw [lT, bytes640]
  simp only [toSA, List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with rfl | rfl | rfl | rfl
  · have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((Sym.load 2 16 4).eval env) ((Sym.load 2 16 4).eval env)) (BitVec.ofNat 64 0)) = true := W.conds (tpC, true) (by simp)
    rw [l2] at hc
    exact absurd hc (by decide)
  · have hc : (!decide (thW.eval env < BitVec.ofNat 64 14411518807585587) && !decide (thW.eval env = BitVec.ofNat 64 14411518807585587)) = true := W.conds (mnC, true) (by simp)
    rw [lT, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_false_iff_not, BitVec.lt_def, ← BitVec.toNat_inj, nat64 (by omega), nat64 (by omega)] at hc
    omega
  · have hc : decide (byW.eval env &&& byW.eval env = BitVec.ofNat 64 0) = true := W.conds (nsC, true) (by simp)
    rw [lB, BitVec.and_self, decide_eq_true_eq, ← BitVec.toNat_inj, nat64 (by omega), nat64 (by omega)] at hc
    omega
  -- The allocation.
  have kE : ∀ {bl : List Region}, (∀ b ∈ foldBl a i P ch tw pw eb, b ∈ bl) → ∀ b ∈ foldK a i P ch tw pw eb, KeptB (a.call rt S m0) bl b := fun h ↦ foldK_kept h
  have E1 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16), (11472, 11480)] st.data.dmem s1.data.dmem := walk_eff he D.pt.run L1 (kE fun _ h ↦ h) fun _ h ↦ absurd h List.not_mem_nil
  have A1 : AtCall k (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ "posix_memalign" 7024 s1 := ⟨p1, W.stop.1, W.stop.2⟩
  have hdi : reg s1.data .rdi = (a.call rt S m0).l + BitVec.ofNat 64 11472 := (W.regs (.rdi, .ptr 0 11472) (by simp)).trans (ev_ptr0 (c := a.call rt S m0) 11472)
  have hsi : reg s1.data .rsi = 128#64 := W.regs (.rsi, .lit 128) (by simp)
  have hdx : reg s1.data .rdx = BitVec.ofNat 64 (640 * a.X.T) := (W.regs (.rdx, byW) (by simp)).trans lB
  refine Goes.cpsR (P := fun st' ↦ ∃ σ', st'.pc = retOf s1.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg s1.data r) ∧
      LSt (a.call rt S m0).dc 16 (Keep (a.call rt S m0) σ s1.data.dmem) [(0, 16), (11472, 11472 + 8)] s1.data σ' st'.data ∧
      (((reg st'.data .rax).setWidth 32 ≠ 0 ∧ LRun (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ' st'.data ∧ Host.refuses) ∨
        ((reg st'.data .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64, WordAt st'.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 11472) 8 q.toNat ∧ q.toNat % (reg s1.data .rsi).toNat = 0 ∧
          Got (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ s1.data.dmem q (640 * a.X.T) σ' st'.data)))
    (fun R cont ↦ A1.run.memalign L.memalign L.fits he A1.rsp A1.df A1.pc (o := 11472) (n := 640 * a.X.T) hdi (by decide) (by decide) ⟨7, by decide, by rw [hsi]; rfl⟩ (by rw [hdx, nat64 (by omega)]) (by omega)
      fun st' σ' a1 a2 a3 a4 ↦ cont st' ⟨σ', a1, a2, a3, a4⟩) ?_
  rintro s2 ⟨σ2, h1, h2, L2, h4⟩ hre hr0
  have L2' := L2.sub (X' := KeepBut (a.call rt S m0) σ s1.data.dmem (fun _ ↦ False) fun _ ↦ False) fun q hq ↦ hq.1
  have bx2 : reg s2.data .rbx = 128#64 := (h2 .rbx rfl).trans (W.regs (.rbx, .lit 128) (by simp))
  have back : ∀ {bl : List Region}, LRun (a.call rt S m0) lines bl sp pf pv σ2 s2.data → AtL k (a.call rt S m0) lines bl sp pf pv σ2 7024 s2 := fun R ↦ A1.back he h1 h2 L2' (fun q hq ↦ (hq.elim id id).elim) R
  rcases h4 with ⟨hax, R, why⟩ | ⟨hax, q, hq, hal, hne, R, -⟩
  · refine slots_refused hp he (back R) hax bx2 (c := s1) ⟨hr0, A1.pc, h1.symm⟩ hre ?_ why
    rw [L2.rsp, A1.rsp, BitVec.add_assoc]; rfl
  have A2 := back R
  rw [hsi] at hal
  have E2 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16), (11472, 11480)] s1.data.dmem s2.data.dmem := L2.eff fun b hb q hq ↦ ((kE fun _ h ↦ h) b hb).keep he A1.run hq
  have r2 : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg s2.data r = reg s1.data r := fun r hr ↦ h2 r ((by decide : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], calleeSaved r = true) r hr)
  -- Its answer.
  refine A2.toBase.walkG hp he A2.pc 0 (fx := []) (w := []) (r := []) sbRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hTm s3 W3 p3 L3 ↦ ?_
  have hcB : ∀ b, T = toSB b → decide ((reg s2.data .rax).setWidth 32 = 0) = !b := by
    rintro b rfl
    have : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg s2.data .rax) (reg s2.data .rax)) (BitVec.ofNat 64 0)) = b := W3.conds (raC, b) (by simp [toSB])
    rw [eax0] at this
    rw [← this, Bool.not_not]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with rfl | rfl
  · exact absurd hax (of_decide_eq_false (hcB _ rfl))
  have E3 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16), (11472, 11480)] s2.data.dmem s3.data.dmem :=
    (walk_eff he A2.run L3 (kE fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ absurd h List.not_mem_nil).mono (fun _ h ↦ h) (by decide)
  have r3 : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg s3.data r = reg s2.data r := fun r hr ↦ W3.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_cons_of_mem _ hr, rfl⟩))
  have r8 : reg s3.data .r8 = q := (W3.regs (.r8, fL 11456) (by simp [toSB])).trans (fl_eval64 (c := a.call rt S m0) (by show WordAt _ _ _ _; rw [lf_eq (a.call rt S m0) 11456]; exact hq))
  have r14 : reg s3.data .r14 = BitVec.ofNat 64 pe := (r3 _ (by simp)).trans ((r2 _ (by simp)).trans ((W.regs (.r14, .load 2 0 8) (by simp)).trans l0))
  have r15 : reg s3.data .r15 = BitVec.ofNat 64 ef := (r3 _ (by simp)).trans ((r2 _ (by simp)).trans ((W.regs (.r15, .load 2 8 8) (by simp)).trans l1))
  have r12 : reg s3.data .r12 = BitVec.ofNat 64 (640 * a.X.T) := (r3 _ (by simp)).trans ((r2 _ (by simp)).trans ((W.regs (.r12, byW) (by simp)).trans lB))
  have r13 : reg s3.data .r13 = BitVec.ofNat 64 (nextL tw.layout (tw.bound ++ [ch])).segments := (r3 _ (by simp)).trans ((r2 _ (by simp)).trans ((W.regs (.r13, .reg .r13) (by simp)).trans D.regs.2))
  have sm : reg s3.data .r14 + reg s3.data .r15 = BitVec.ofNat 64 a.X.T := by rw [r14, r15, ← BitVec.ofNat_add, hsum]
  -- To the loops.
  refine p3.walkG hp he W3.stop 0 (fx := []) (w := []) (r := []) sdRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hTm s4 W4 p4 L4 ↦ ?_
  have E4 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) (((0, 16) :: T.fr) ++ [(11472, 11480)]) s3.data.dmem s4.data.dmem :=
    (walk_eff he p3.run L4 (kE fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ absurd h List.not_mem_nil).mono (fun _ h ↦ h) (by
      simp only [toSD, List.mem_cons, List.not_mem_nil, or_false] at hTm
      rcases hTm with rfl | rfl | rfl | rfl <;> decide)
  have I4 : ∀ {u : Nat} {cs : List (SBool × Bool)} {rs : List (Reg64 × Sym)}, T = { stop := .at u, conds := cs, regs := rs ++ sdR } →
      SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ2 pw eb q (nextL tw.layout (tw.bound ++ [ch])).segments 0 s4.data := by
    rintro u cs rs rfl
    have g : ∀ p ∈ sdR, reg s4.data p.1 = p.2.eval _ := fun p hp ↦ W4.regs p (List.mem_append_right _ hp)
    exact ⟨D.toE.eff ((E1.trans E2).trans (E3.trans E4)) (by decide) (p4.sub (List.sublist_cons_self ..)), p4, fun _ h ↦ absurd h (Nat.not_lt_zero _), (g (.rbx, .reg .r13) (by simp [sdR])).trans r13,
      ((g (.rdi, .ptr 0 5328) (by simp [sdR])).trans (ev_ptr0 (c := a.call rt S m0) 5328)).trans (lf_eq (a.call rt S m0) 5312).symm, (g (.r8, .reg .r8) (by simp [sdR, keepRs])).trans r8, (g (.r9, thR) (by simp [sdR])).trans sm,
      (g (.r10, thR) (by simp [sdR])).trans sm, (g (.r12, .reg .r12) (by simp [sdR, keepRs])).trans r12⟩
  have e4 : t4.eval (sE s3.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (a.X.T % 4) := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg s3.data .r14 + reg s3.data .r15)) (BitVec.ofNat 64 3) = _
    rw [sm, mod4_apply]
  have eS : smT.eval (sE s3.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = decide (a.X.T < 4) := by
    show decide (reg s3.data .r15 + reg s3.data .r14 - BitVec.ofNat 64 1 < BitVec.ofNat 64 3) = _
    rw [BitVec.add_comm, sm, show BitVec.ofNat 64 a.X.T - BitVec.ofNat 64 1 = BitVec.ofNat 64 (a.X.T - 1) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
    exact decide_eq_decide.mpr (by rw [BitVec.lt_def, nat64 (by omega), nat64 (by decide)]; omega)
  have fin : ∀ {s5 : MachineState}, s5.pc = Host.addrOf (k + 7083) → SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ2 pw eb q (nextL tw.layout (tw.bound ++ [ch])).segments a.X.T s5.data →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7096) ∧ ∃ σ' sl, SlotCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ' pw eb sl st'.data) s5 := fun hpc5 H5 ↦
    (H5.words hp he hT rfl hal hpc5).mono fun _ ⟨g1, g2⟩ ↦ ⟨g1, _, _, g2⟩
  have rest : ∀ {s5 : MachineState}, s5.pc = Host.addrOf (k + 7070) → 0 < a.X.T % 4 → SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ2 pw eb q (nextL tw.layout (tw.bound ++ [ch])).segments (4 * (a.X.T / 4)) s5.data →
      reg s5.data .rcx = BitVec.ofNat 64 (4 * (a.X.T / 4)) → reg s5.data .rax = BitVec.ofNat 64 (a.X.T % 4) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7096) ∧ ∃ σ' sl, SlotCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ' pw eb sl st'.data) s5 := fun {s5} hpc5 hpos H5 cx ax ↦ by
    refine H5.pt.walkS hp he hpc5 0 (fx := []) (w := []) (r := []) sfRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
      (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hTm s6 W6 p6 L6 ↦ ?_
    obtain rfl := List.mem_singleton.mp hTm
    have L6' : LSt (a.call rt S m0).dc 16 (KeepBut (a.call rt S m0) σ2 s5.data.dmem (fun _ ↦ False) (BlB [(q + BitVec.ofNat 64 (640 * (4 * (a.X.T / 4))), 0)])) [(0, 16)] s5.data σ2 s6.data :=
      L6.sub fun p hp ↦ ⟨hp.1, hp.2.1, fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil⟩
    have H6 := H5.grow he (d := 0) (by omega) p6 L6' (fun r hr ↦ W6.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))) fun _ h ↦ absurd h (Nat.not_lt_zero _)
    refine (H6.last hp he (a.X.T % 4 - 1) (t := 0) (by omega) W6.stop ?_ ?_ ?_).bind fun s7 ⟨g1, g2⟩ ↦ fin g1 g2
    · refine (W6.regs (.rcx, .bin .add .W64 (.reg .r8) (.bin .shl .W64 (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 4))) (.lit 7))) (by simp [toSF])).trans ?_
      show reg s5.data .r8 + BinOp.apply .shl .W64 (reg s5.data .rcx + reg s5.data .rcx * BitVec.ofNat 64 4) (BitVec.ofNat 64 7) = _
      rw [H5.r8, cx, slot640]
    · exact W6.regs (.rdx, .lit 0) (by simp [toSF])
    · refine (W6.regs (.rax, .bin .add .W64 r7 (.bin .mul .W64 r7 (.lit 4))) (by simp [toSF])).trans ?_
      show BinOp.apply .shl .W32 (reg s5.data .rax) (BitVec.ofNat 64 7) + BinOp.apply .shl .W32 (reg s5.data .rax) (BitVec.ofNat 64 7) * BitVec.ofNat 64 4 = _
      rw [ax, shl32_7 (by omega)]
  simp only [toSD, List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with e | e | e | e
  · subst e
    have hc : decide (reg s3.data .r8 &&& reg s3.data .r8 = BitVec.ofNat 64 0) = true := W4.conds (.cmp .eq .W64 (.bin .and .W64 (.reg .r8) (.reg .r8)) (.lit 0), true) (by simp)
    rw [r8, BitVec.and_self, decide_eq_true_eq] at hc
    exact absurd hc hne
  · subst e
    have hc : decide ((reg s3.data .r14 + reg s3.data .r15) &&& (reg s3.data .r14 + reg s3.data .r15) = BitVec.ofNat 64 0) = true := W4.conds (.cmp .eq .W64 (.bin .and .W64 thR thR) (.lit 0), true) (by simp)
    rw [sm, BitVec.and_self, decide_eq_true_eq, ← BitVec.toNat_inj, nat64 (by omega), nat64 (by decide)] at hc
    omega
  · have H4 := I4 e
    subst e
    have hc := W4.conds (.not smT, true) (by simp)
    have hc : (!smT.eval _) = true := hc
    rw [eS, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    refine .of ((H4.four hp he hT (a.X.T / 4 - 1) (t := 0) (by omega) W4.stop (W4.regs (.rcx, .lit 0) (by simp)) ?_ ?_ ((W4.regs (.rax, t4) (by simp)).trans e4)).bind fun s5 hs ↦ ?_)
    · refine ((W4.regs (.rsi, .reg .r8) (by simp)).trans r8).trans (BitVec.add_zero _).symm
    · refine (W4.regs (.rdx, .bin .and .W64 thR (.lit 18014398509481980)) (by simp)).trans ?_
      show (reg s3.data .r14 + reg s3.data .r15) &&& BitVec.ofNat 64 18014398509481980 = _
      rw [sm, and_mask2 (by omega)]
    · rcases hs with ⟨g1, g2⟩ | ⟨g1, g2, g3, g4, g5⟩
      · exact fin g1 g2
      · exact rest g1 g2 g3 g4 g5
  · have H4 := I4 e
    subst e
    have hc := W4.conds (.not smT, false) (by simp)
    have hc : (!smT.eval _) = false := hc
    rw [eS, Bool.not_eq_false', decide_eq_true_eq] at hc
    have h0 : 4 * (a.X.T / 4) = 0 := by omega
    exact .of (rest W4.stop (by omega) (by rw [h0]; exact H4) (by rw [h0]; exact W4.regs (.rcx, .lit 0) (by simp)) ((W4.regs (.rax, t4) (by simp)).trans e4))

end

#guard_axioms FoldD.slots

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
