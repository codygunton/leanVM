module

public import ProverAsm.Bus.X64.Products.Round.Frame
public import ProverAsm.Bus.X64.Products.Kit.EqTable
public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Kit.Entry
public import ProverAsm.Bus.X64.Products.Two.EqCuts
public import ProverAsm.Bus.X64.Products.Two.Enter
public import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.Products.Split.Run
import ProverAsm.Bus.X64.Products.Split.Ok
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# A step of two levels: the weights of the first messages (2773 to 3207)

`first_eq`: `SplitEq::new` of the point's coordinates but the first (`Split.split_run` at `Split.firstC`), at 1216. `FirstEq` is what the loop over the three trees reads of it.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Statement.Transcript
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Split
open ProverAsm.Bus.X64.Products.Round (ofNat_of_toNat lowOf lowS_eval es_part x8_keep shl_apply)
open ProverAsm.Bus.X64.Products.Roots (treesOf)
open ProverAsm.Model.Gkr (SplitEq)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The weights of the first messages**: the `SplitEq` at 1216 in the buffers `W`; the words that the loop over the trees reads of it, with the mask of the bits above the low coordinates' number; the addresses of the
three states at 1344. -/
structure FirstEq (m0 : MachineData) (W : EqBufs) (eq : SplitEq) (m : MachineData) : Prop where
  weights : WeightsAt m.dmem (gf m0 1216) W eq
  lo : FW m0 m 280 W.lo.ptr.toNat ∧ FW m0 m 288 eq.lo.size
  hi : FW m0 m 432 W.hi.ptr.toNat ∧ FW m0 m 376 eq.hi.size
  bits : FW m0 m 272 eq.loBits ∧ eq.loBits < 59
  mask : FW m0 m 456 (BitVec.allOnes 64 <<< eq.loBits).toNat
  states : ∀ t : Fin 3, FW m0 m (1344 + 8 * t.val) (gf m0 (1808 + 104 * t.val)).toNat

end

/-- The address and the number of the high coordinates. -/
theorem first_hi [Kraken.Labels] {env : Env} {a p : BitVec 64} {n b c : Nat} (h18 : env.vars 18 = a) (h19 : env.vars 19 = BitVec.ofNat 64 n) (h20 : env.vars 20 = BitVec.ofNat 64 b) (ha : p = off a 24) (hn : n = b + c) :
    firstC.hiA.eval env = off p (24 * b) ∧ firstC.hiN.eval env = BitVec.ofNat 64 c := by
  constructor
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64 (env.vars 18) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.vars 20) (BinOp.apply .mul .W64 (env.vars 20) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))) = _
    rw [h18, h20, ha]
    simp only [Lin.add_apply, Lin.mul_apply, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, off]
    rw [show (b + b * 2) * 8 = 24 * b by omega, ← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 24)]
  · show BinOp.apply .sub .W64 (env.vars 19) (env.vars 20) = _
    rw [h19, h20, Round.sub_apply, hn]
    refine ofNat_of_toNat ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

theorem bits_eval : ∀ b < 64, BinOp.apply .and .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 63) = BitVec.ofNat 64 b := by decide +kernel

theorem first_within : within firstC.wr EqW.wr = true := by decide

section
variable [Host] {rt : Runtime} {k S Sr Sc : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {j : Nat} {x : RoundState} {sp : Sponge} {bytes : List UInt8}
  {lines : Nat → BitVec 64 × Nat} {B : Bufs} {P R : Buf} {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer} {st s0 : MachineState} {Q : MachineState → Prop}

/-- The blocks of a step of two levels besides the trees' and the proof's. -/
def stepBlocks (P R : Buf) (L : Fin 3 → TreeBufs) : List (BitVec 64 × Nat) := P.block 24 ++ R.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks

set_option maxHeartbeats 1000000 in
/-- **The weights of the first messages are built**: from 2773 to the head of the loop over the three trees. The bounds check at 2776 does not fail, as the step is not from the root. -/
theorem first_eq (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k)
    (Qe : EqEntry S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0) (hspec : EqTableAbort rt Sc tb cell sc.off) (hSc : 160 ≤ Sc) (hS : eqStack Sc + 3184 ≤ S) (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hD : g.D ≤ 60)
    (h : OpenHead rt S σ T pool wp tb cell sc g m0 j x sp bytes σ' lines B P R L ls st.data) (hpc : st.pc = Host.addrOf (k + 2773)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' lines' W, st'.pc = Host.addrOf (k + 3207) →
      Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps EqW.wr (treesOf B g ++ stepBlocks P R L) st.data lines' (depth m0) (treesOf B g) (W.blocks ++ stepBlocks P R L) σ'' B.proof sp bytes st'.data →
      FirstEq m0 W (SplitEq.new (x.s.point.drop 1)) st'.data → reg st'.data .rcx = gf m0 1344 → reg st'.data .rdx = 0 → reg st'.data .r14 = BitVec.ofNat 64 (SplitEq.new (x.s.point.drop 1)).loBits → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have h0 := h.step
  have hlt := h.lt
  have hk := (kept_body H).mp h0.walking.kept
  have hpl := h0.point.1
  have hleft := h0.two.1
  obtain ⟨n, hn⟩ : ∃ n, x.s.point.length = n + 1 := ⟨x.s.point.length - 1, by omega⟩
  have hb : lowOf n ≤ n := by unfold lowOf; omega
  have hd : (x.s.point.drop 1).length = n := by rw [List.length_drop]; omega
  obtain ⟨zs, ws, hpt, hzl, hwl, hW⟩ := coords_split (x.s.point.drop 1)
  rw [hd] at hzl hwl
  have wl : FW m0 st.data 504 (n + 1) := by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h0.point.2.1.len
    rwa [hn, show off (gf m0 488) 16 = gf m0 504 from (gf_add m0 488 16).symm] at this
  have wpt : FW m0 st.data 496 P.ptr.toNat := by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h0.point.2.1.ptr
    rwa [show off (gf m0 488) 8 = gf m0 496 from (gf_add m0 488 8).symm] at this
  let l2 := stepBlocks P R L
  have P0 : Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps EqW.wr (treesOf B g ++ l2) st.data lines (depth m0) (treesOf B g) l2 σ' B.proof sp bytes st.data :=
    Path.start hk h0.walking.transcript fun _ h ↦ h
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 (n + 1), P.ptr]
  have hrs : EqW.start.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  refine P0.want H (psIn g m0) hp (c := (0, 0)) EqW.start_ok.1 EqW.start_ok.2 hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G _ _ ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hp']
    exact (hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
  · simp only [EqW.start, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    exacts [frame_in H hrs (.ofNat wl), frame_in H hrs (.of wpt rfl)]
  · simp only [EqW.wStart, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hp'
  · -- A coordinate is there.
    exfalso
    have e1 : CmpOp.eq.apply .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (n + 1)) (BitVec.ofNat 64 (n + 1))) (BitVec.ofNat 64 0) = true := G.conds.1
    rw [Lin.and_apply, BitVec.and_self] at e1
    have := of_decide_eq_true (cmp_eq (by omega) (by decide) e1).symm
    omega
  obtain ⟨P1, q1⟩ := hlv rfl
  obtain ⟨-, -, -, r1, w1, -⟩ := G.live rfl
  have vleft : EqW.leftS.eval (EqW.start.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 n := by
    show BinOp.apply .sub .W64 (BitVec.ofNat 64 (n + 1)) (BitVec.ofNat 64 1) = _
    rw [Round.sub_apply]
    refine ofNat_of_toNat ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have vlow := (lowS_eval vleft (by omega)).trans (congrArg _ hzl.symm)
  obtain ⟨g1, g2⟩ := G.stop _ rfl
  have hsi : reg st1.data .rsi = off P.ptr 24 := r1.2.1.trans (Lin.add_apply _ _)
  have hcap := h0.point.2.1.le
  have hPm : 0 < n → (P.ptr, 24 * P.cap) ∈ treesOf B g ++ l2 := fun h0 ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_singleton_self _)))
  have inP : 0 < n → ∀ q, InRange (reg st1.data .rsi) (24 * (zs.length + ws.length)) q → InRange P.ptr (24 * P.cap) q := fun h0 q hq ↦ by
    rw [hsi] at hq
    have h3 : (q - off P.ptr 24).toNat < 24 * (zs.length + ws.length) := hq
    have e : q = P.ptr + BitVec.ofNat 64 (24 + (q - off P.ptr 24).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
    rw [e]; exact inRange_lt' (by omega)
  have hes : EsAt st1.data.dmem (reg st1.data .rsi) (zs ++ ws) := by
    have := es_part (ys := x.s.point.take 1) (zs := x.s.point.drop 1) (ws := []) h0.point.2.2 (by rw [List.append_nil, List.take_append_drop])
    rw [List.length_take, Nat.min_eq_left (by omega), hpt, Nat.mul_one, ← hsi] at this
    refine Ag.es this fun i hi ↦ ?_
    rw [List.length_append] at hi
    exact P1.own _ (hPm (by omega)) _ (inP (by omega) _ (inRange_lt' hi))
  refine split_run firstC_ok H (psIn g m0) hp Qe hspec hSc hS hpm hSr hop (a := P.ptr) (n := BitVec.ofNat 64 n) (by omega) (by omega) (Path.start P1.kept P1.tr fun _ h ↦ h) hes (bb := (P.ptr, 24 * P.cap))
    (fun h ↦ ⟨hPm (by omega), inP (by omega)⟩) (fun env h1 h2 ↦ ?_) (fun env h1 h2 ↦ ?_) ?_ ?_ g1 g2 (r1.1.trans (frame_ptr H hrs 1472)) (r1.2.2.1.trans vlow) hs1 stop
    fun st2 σ2 lines2 b1 b2 e hpc2 P2 M R2 W2 w2 w3 w4 hs2 ↦ ?_
  · exact (first_hi (n := n) (c := ws.length) (env := { env with vars := fun i ↦ if i = 19 then BitVec.ofNat 64 n else env.vars i }) h1 rfl h2 hsi (by omega)).1
  · exact (first_hi (p := off (env.vars 18) 24) rfl h1 h2 rfl (by omega)).2
  · intro x' hx'
    simp only [firstC, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    exacts [r1.2.2.2.1, r1.2.2.2.2.1.trans vleft]
  · intro x' hx'
    rw [List.mem_singleton.mp hx']
    have : FW m0 st1.data 272 ((lowS EqW.leftS).eval (EqW.start.envAt k (ghosts m0 vs) st.data)).toNat := w1.1
    rw [vlow] at this
    exact this
  -- After the second table.
  have hp1 : 2 ^ zs.length ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 : 2 ^ ws.length ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  have hcs := M.eight.cap
  have P3 := P1.join P2 (fun _ h ↦ h) first_within
  let vs2 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 (2 ^ zs.length), e.ptr, BitVec.ofNat 64 zs.length, b1, BitVec.ofNat 64 (2 ^ zs.length), BitVec.ofNat 64 e.cap, BitVec.ofNat 64 (2 ^ ws.length), b2, BitVec.ofNat 64 (2 ^ ws.length)]
  have hrs2 : EqW.last.regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
  refine P3.want H (psIn g m0) hp (c := (0, 0)) EqW.last_ok.1 EqW.last_ok.2 hrs2 (fun _ h ↦ by cases h) .nil hpc2 (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs2 ⟨fun st3 G3 hs3 hlv3 ↦ ?_, trivial⟩
  · simp only [EqW.last, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    exacts [(P3.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs2 0).symm, R2 (.r12, 22) (.head _), R2 (.r14, 20) (.tail _ (.head _)), R2 (.r15, 24) (.tail _ (.tail _ (.head _)))]
  · simp only [EqW.last, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [frame_in H hrs2 (.of (W2 (280, 21) (.head _)) rfl), frame_in H hrs2 (.of (W2 (288, 22) (.tail _ (.head _))) rfl), frame_in H hrs2 (.of (W2 (128, 23) (.tail _ (.tail _ (.head _)))) (by show (BitVec.ofNat 64 e.cap).toNat = _; rw [hcs]; rfl)),
      frame_in H hrs2 (.ofNat w2), frame_in H hrs2 (.of w3 rfl), frame_in H hrs2 (.ofNat w4)]
  obtain ⟨P4, q4⟩ := hlv3 rfl
  obtain ⟨-, -, -, r5, w5, -⟩ := G3.live rfl
  have own : ∀ {b : BitVec 64 × Nat}, b ∈ treesOf B g ++ B.proof.block 1 ++ ((b2, 24 * 2 ^ ws.length) :: (e.block 192 ++ (b1, 24 * 2 ^ zs.length) :: l2)) → ∀ q, InRange b.1 b.2 q → st3.data.dmem.get? q = st2.data.dmem.get? q :=
    fun hb q hq ↦ q4 q (P3.kept.own_stk H hb hq) fun h ↦ (h rfl).elim
  have hsz : ∀ {r : List E}, (eqTable r).size = 2 ^ r.length := ProverAsm.Model.Gkr.size_eqTable _
  have M3 : SplitMem st3.data.dmem zs ws b1 b2 e := ⟨M.eight, Ag.es M.low fun i hi ↦ own (b := (b1, 24 * 2 ^ zs.length)) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) _ (inRange_lt' (by rwa [Array.length_toList, hsz] at hi)),
    Ag.es M.high fun i hi ↦ own (b := (b2, 24 * 2 ^ ws.length)) (List.mem_append_right _ List.mem_cons_self) _ (inRange_lt' (by rwa [Array.length_toList, hsz] at hi)), fun u hu ↦ x8_keep (M.lanes u hu) fun i hi ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact own (b := (e.ptr, 192 * e.cap)) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_singleton_self _)))) _ (inRange_lt' (by simp only; omega)), M.ok1, M.ok2⟩
  let W : EqBufs := ⟨⟨b1, 2 ^ zs.length⟩, ⟨b2, 2 ^ ws.length⟩, e⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, c1, c2, c3, c4, c5, c6, c7, c8, c9, -⟩ := w5
  have nat : ∀ {o v : Nat}, v < 2 ^ 64 → FW m0 st3.data o (BitVec.ofNat 64 v).toNat → FW m0 st3.data o v := fun hv h ↦ by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
  have bv : EqW.bitsS.eval (EqW.last.envAt k (ghosts m0 vs2) st2.data) = BitVec.ofNat 64 zs.length := bits_eval _ (by omega)
  have mv : EqW.maskS.eval (EqW.last.envAt k (ghosts m0 vs2) st2.data) = BitVec.allOnes 64 <<< zs.length := by
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (EqW.bitsS.eval _) = _
    rw [bv, shl_apply _ (by omega)]
    rfl
  refine cont st3 σ2 lines2 W (G3.stop _ rfl) (P4.perm ?_) ?_ (r5.1.trans (frame_ptr H hrs2 1344)) r5.2.1 (r5.2.2.1.trans (bv.trans (congrArg _ ?_))) hs3
  · have e1 : (Buf.mk b1 (2 ^ zs.length)).block 24 = [(b1, 24 * 2 ^ zs.length)] := by rw [Buf.block, ite_eq_right (by have := Nat.two_pow_pos zs.length; simp only; omega)]
    have e2 : (Buf.mk b2 (2 ^ ws.length)).block 24 = [(b2, 24 * 2 ^ ws.length)] := by rw [Buf.block, ite_eq_right (by have := Nat.two_pow_pos ws.length; simp only; omega)]
    show ((Buf.mk b1 (2 ^ zs.length)).block 24 ++ (Buf.mk b2 (2 ^ ws.length)).block 24 ++ e.block 192 ++ l2).Perm _
    rw [e1, e2, List.perm_iff_count]
    intro z
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  rw [hW]
  refine ⟨weights_at (by omega) (by omega) M3 fun i hi ↦ ?_, ⟨c1, by rw [hsz]; exact nat (by omega) c2⟩, ⟨c3, by rw [hsz]; exact nat (by omega) c4⟩, ⟨nat (show zs.length < 2 ^ 64 by omega) (by rw [← bv]; exact c5), by show zs.length < 59; omega⟩,
    by rw [← mv]; exact c6, fun t ↦ ?_⟩
  · match i, hi with
    | 0, _ => exact a0
    | 1, _ => exact a1
    | 2, _ => exact a2
    | 3, _ => exact a3
    | 4, _ => exact a4
    | 5, _ => exact a5
    | 6, _ => exact a6
    | 7, _ => exact a7
    | 8, _ => exact a8
    | 9, _ => exact a9
  · match t with
    | 0 => rw [← frame_ptr (k := k) (st := st2) H hrs2]; exact c7
    | 1 => rw [← frame_ptr (k := k) (st := st2) H hrs2]; exact c8
    | 2 => rw [← frame_ptr (k := k) (st := st2) H hrs2]; exact c9
  · rw [hW]

end

#guard_axioms first_eq

end ProverAsm.Bus.X64.Products.Two
