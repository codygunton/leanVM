module

public import ProverAsm.Bus.X64.Products.Round.Step
public import ProverAsm.Bus.X64.Products.Kit.EqTable
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.Products.Round.WeightsWalks
import ProverAsm.Bus.X64.Products.Split.Run
import ProverAsm.Bus.X64.Products.Split.Ok
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Kit.Stops
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# The next message's weights are built

`weights`: from the challenge (5433) to the next message's weights (6251): `SplitEq::new` of the point's coordinates from `r + 2` on (`Split.split_run` at `Split.roundC`). Its other ends are refused allocations. The bounds
check at 5437 does not fail, since one more round follows.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Split
open ProverAsm.Bus.X64.Products.Roots (treesOf)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- The address and the number of the high coordinates. -/
theorem round_hi [Kraken.Labels] {env : Env} {a p : BitVec 64} {n b c : Nat} (h18 : env.vars 18 = a) (h19 : env.vars 19 = BitVec.ofNat 64 n) (h20 : env.vars 20 = BitVec.ofNat 64 b) (ha : a = p) (hn : n = b + c) :
    roundC.hiA.eval env = off p (24 * b) ∧ roundC.hiN.eval env = BitVec.ofNat 64 c := by
  constructor
  · show BinOp.apply .add .W64 (env.vars 18) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.vars 20) (BinOp.apply .mul .W64 (env.vars 20) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [h18, h20, ha]
    simp only [Lin.add_apply, Lin.mul_apply, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
    rw [show (b + b * 2) * 8 = 24 * b by omega]
  · show BinOp.apply .sub .W64 (env.vars 19) (env.vars 20) = _
    rw [h19, h20, sub_apply, hn]
    refine ofNat_of_toNat ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

public section

variable [Host] {rt : Runtime} {k S Sr Sc : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {rw' : List (BitVec 64 × Nat)} {j r : Nat}

/-- **The next message's weights are built** (`RoundParts.weights`). -/
theorem weights (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw') (hl : ∀ b ∈ psRest g, b ∈ σ.live)
    (hp : Placed productsCode k) (Qe : EqEntry S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0) (hspec : EqTableAbort rt Sc tb cell sc.off) (hSc : 160 ≤ Sc) (hS : eqStack Sc + 3184 ≤ S)
    (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hD : g.D ≤ 60) :
    Part k 5433 (PushedAt rt S σ T pool wp tb cell sc g m0 j r) (At k 6251 (WeightsHere rt S σ T pool wp tb cell sc g m0 j r)) := by
  rintro m ⟨x, y, c, sp, bytes, σ1, lines, B, P, R, L, ls, h⟩
  have h0 := h.round
  have hm := h.more
  have hk := (kept_body H).mp h0.walking.kept
  have hps : PsIn rw' (reg m0 .rdx) g.ps := ⟨hr _ List.mem_cons_self, fun b hb ↦ hr b (List.mem_cons_of_mem _ hb)⟩
  have hpl := h0.point.1
  have hleft := h0.two.1
  obtain ⟨n, hn⟩ : ∃ n, x.s.point.length = n + (r + 2) := ⟨x.s.point.length - (r + 2), by omega⟩
  have hb : lowOf n ≤ n := by unfold lowOf; omega
  have hd : (x.s.point.drop (r + 2)).length = n := by rw [List.length_drop]; omega
  obtain ⟨zs, ws, hpt, hzl, hwl, hW⟩ := coords_split (x.s.point.drop (r + 2))
  rw [hd] at hzl hwl
  have wl : FW m0 m 504 (n + (r + 2)) := by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h0.point.2.1.len
    rwa [hn, show off (gf m0 488) 16 = gf m0 504 from (gf_add m0 488 16).symm] at this
  have wpt : FW m0 m 496 P.ptr.toNat := by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h0.point.2.1.ptr
    rwa [show off (gf m0 488) 8 = gf m0 496 from (gf_add m0 488 8).symm] at this
  let l2 := P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ []
  have P0 : Path rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 (reg m0 .rdx) g.ps Weights.wr (treesOf B g ++ l2) m lines (depth m0) (treesOf B g) l2 σ1 B.proof sp bytes m :=
    Path.start hk h0.walking.transcript fun _ h ↦ h
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 r, BitVec.ofNat 64 (n + (r + 2)), P.ptr]
  have hrs : Weights.start.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  refine P0.want (st := ⟨m, Host.addrOf (k + 5433)⟩) H hps hp (c := (0, 0)) Weights.start_ok.1 Weights.start_ok.2 hrs (fun _ h ↦ by cases h) .nil rfl (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ ?_) (Reaches.refl _) ⟨fun st1 G _ _ ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · simp only [Weights.start, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    exacts [(hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, h.rbx]
  · simp only [Weights.start, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    exacts [frame_in H hrs (.ofNat wl), frame_in H hrs (.of wpt rfl)]
  · simp only [Weights.wStart, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hp'
  · -- The bounds check: at least `r + 2` coordinates.
    exfalso
    have e1 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (n + (r + 2))) (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 r)) = true := G.conds.1
    rw [Lin.add_apply, ← BitVec.ofNat_add] at e1
    have := of_decide_eq_true (cmp_ult (by omega) (by omega) e1).symm
    omega
  obtain ⟨P1, q1⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
  have vleft := leftS_eval (env := Weights.start.envAt k (ghosts m0 vs) m) (r := r) (n := n) rfl rfl
  have vlow := (lowS_eval vleft (by omega)).trans (congrArg _ hzl.symm)
  have vfrom := fromS_eval (env := Weights.start.envAt k (ghosts m0 vs) m) (r := r) rfl
  obtain ⟨g1, g2⟩ := G.stop _ rfl
  have hsi : reg st1.data .rsi = off P.ptr (24 * (r + 2)) := r1.2.1.trans vfrom
  have hcap := h0.point.2.1.le
  have hPm : 0 < n → (P.ptr, 24 * P.cap) ∈ treesOf B g ++ l2 := fun h0 ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_singleton_self _))))
  have inP : 0 < n → ∀ q, InRange (reg st1.data .rsi) (24 * (zs.length + ws.length)) q → InRange P.ptr (24 * P.cap) q := fun h0 q hq ↦ by
    rw [hsi] at hq
    have h3 : (q - off P.ptr (24 * (r + 2))).toNat < 24 * (zs.length + ws.length) := hq
    have e : q = P.ptr + BitVec.ofNat 64 (24 * (r + 2) + (q - off P.ptr (24 * (r + 2))).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
    rw [e]; exact inRange_lt' (by omega)
  have hes : EsAt st1.data.dmem (reg st1.data .rsi) (zs ++ ws) := by
    have := es_part (ys := x.s.point.take (r + 2)) (zs := x.s.point.drop (r + 2)) (ws := []) h0.point.2.2 (by rw [List.append_nil, List.take_append_drop])
    rw [List.length_take, Nat.min_eq_left (by omega), hpt, ← hsi] at this
    refine Ag.es this fun i hi ↦ ?_
    rw [List.length_append] at hi
    exact P1.own _ (hPm (by omega)) _ (inP (by omega) _ (inRange_lt' hi))
  refine split_run roundC_ok H hps hp Qe hspec hSc hS hpm hSr (fun b hb ↦ hl b hb) (a := off P.ptr (24 * (r + 2))) (n := BitVec.ofNat 64 n) (by omega) (by omega) (Path.start P1.kept P1.tr fun _ h ↦ h) hes (bb := (P.ptr, 24 * P.cap))
    (fun h ↦ ⟨hPm (by omega), inP (by omega)⟩) (fun env h1 h2 ↦ ?_) (fun env h1 h2 ↦ ?_) ?_ (fun _ h ↦ by cases h) g1 g2 (r1.1.trans (frame_ptr H hrs 1472)) (r1.2.2.1.trans vlow) hs1 (fun _ h ↦ .inr h)
    fun st2 σ2 lines2 b1 b2 e hpc2 P2 M R2 W2 w0 w1 w2 hs2 ↦ ?_
  · exact (round_hi (n := n) (c := ws.length) (env := { env with vars := fun i ↦ if i = 19 then BitVec.ofNat 64 n else env.vars i }) h1 rfl h2 hsi.symm (by omega)).1
  · exact (round_hi (p := env.vars 18) rfl h1 h2 rfl (by omega)).2
  · intro x' hx'
    simp only [roundC, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl
    exacts [r1.2.2.2.1.trans vfrom, r1.2.2.2.2.1.trans vleft, r1.2.2.2.2.2.1.trans vlow]
  -- After the second table: the words are put together at 1728.
  have hp1 : 2 ^ zs.length ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 : 2 ^ ws.length ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  have hcs := M.eight.cap
  have P3 := P1.join P2 (fun _ h ↦ h) (by decide : within roundC.wr Weights.wr = true)
  let vs2 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 (2 ^ zs.length), e.ptr, BitVec.ofNat 64 zs.length, b1, BitVec.ofNat 64 (2 ^ zs.length), BitVec.ofNat 64 e.cap, BitVec.ofNat 64 (2 ^ ws.length), b2, BitVec.ofNat 64 (2 ^ ws.length)]
  have hrs2 : Weights.last.regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
  refine P3.want H hps hp (c := (0, 0)) Weights.last_ok.1 Weights.last_ok.2 hrs2 (fun _ h ↦ by cases h) .nil hpc2 (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs2 ⟨fun st3 G3 _ hlv3 ↦ ?_, trivial⟩
  · simp only [Weights.last, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    exacts [(P3.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs2 0).symm, R2 (.r12, 22) (.head _), R2 (.r14, 24) (.tail _ (.head _)), R2 (.r15, 20) (.tail _ (.tail _ (.head _))), R2 (.rbx, 21) (.tail _ (.tail _ (.tail _ (.head _))))]
  · simp only [Weights.last, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl
    exacts [frame_in H hrs2 (.of (W2 (224, 22) (.head _)) rfl), frame_in H hrs2 (.of (W2 (128, 23) (.tail _ (.head _))) (by show (BitVec.ofNat 64 e.cap).toNat = _; rw [hcs]; rfl)), frame_in H hrs2 (.ofNat w0), frame_in H hrs2 (.of w1 rfl), frame_in H hrs2 (.ofNat w2)]
  obtain ⟨P4, q4⟩ := hlv3 rfl
  obtain ⟨-, -, -, -, w4, -⟩ := G3.live rfl
  have own : ∀ {b : BitVec 64 × Nat}, b ∈ treesOf B g ++ B.proof.block 1 ++ ((b2, 24 * 2 ^ ws.length) :: (e.block 192 ++ (b1, 24 * 2 ^ zs.length) :: l2)) → ∀ q, InRange b.1 b.2 q → st3.data.dmem.get? q = st2.data.dmem.get? q :=
    fun hb q hq ↦ q4 q (P3.kept.own_stk H hb hq) fun h ↦ (h rfl).elim
  have hsz : ∀ {r : List E}, (eqTable r).size = 2 ^ r.length := ProverAsm.Model.Gkr.size_eqTable _
  have M3 : SplitMem st3.data.dmem zs ws b1 b2 e := ⟨M.eight, Ag.es M.low fun i hi ↦ own (b := (b1, 24 * 2 ^ zs.length)) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) _ (inRange_lt' (by rwa [Array.length_toList, hsz] at hi)),
    Ag.es M.high fun i hi ↦ own (b := (b2, 24 * 2 ^ ws.length)) (List.mem_append_right _ List.mem_cons_self) _ (inRange_lt' (by rwa [Array.length_toList, hsz] at hi)), fun u hu ↦ x8_keep (M.lanes u hu) fun i hi ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact own (b := (e.ptr, 192 * e.cap)) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_singleton_self _)))) _ (inRange_lt' (by simp only; omega)), M.ok1, M.ok2⟩
  let W : EqBufs := ⟨⟨b1, 2 ^ zs.length⟩, ⟨b2, 2 ^ ws.length⟩, e⟩
  have hww : WeightsAt st3.data.dmem (gf m0 1728) W (nextWeights x r) := by
    rw [nextWeights, hW]
    refine weights_at (by omega) (by omega) M3 fun i hi ↦ ?_
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := w4
    match i, hi with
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
  refine .done _ (.inl ⟨G3.stop _ rfl, x, y, c, sp, bytes, σ2, lines2, B, P, R, L, W, ls, h0.move ((kept_body H).mpr (P4.kept.perm ?_)) P4.rbp P4.frame (by decide +kernel) (P4.own.sub fun b hb ↦ ?_) P4.tr, hm, hww, P4.r13.trans h.r13⟩)
  · have e1 : (Buf.mk b1 (2 ^ zs.length)).block 24 = [(b1, 24 * 2 ^ zs.length)] := by rw [Buf.block, ite_eq_right (by have := Nat.two_pow_pos zs.length; simp only; omega)]
    have e2 : (Buf.mk b2 (2 ^ ws.length)).block 24 = [(b2, 24 * 2 ^ ws.length)] := by rw [Buf.block, ite_eq_right (by have := Nat.two_pow_pos ws.length; simp only; omega)]
    show (B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ ((Buf.mk b1 (2 ^ zs.length)).block 24 ++ (Buf.mk b2 (2 ^ ws.length)).block 24 ++ e.block 192))).Perm _
    rw [e1, e2]
    refine List.Perm.append_left (B.blocks g) ?_
    rw [List.perm_iff_count]
    intro z
    simp only [l2, List.count_append, List.count_cons, List.count_nil]
    omega
  · exact (List.mem_append.mp hb).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ h)

end

end ProverAsm.Bus.X64.Products.Round

#guard_axioms ProverAsm.Bus.X64.Products.Round.weights
