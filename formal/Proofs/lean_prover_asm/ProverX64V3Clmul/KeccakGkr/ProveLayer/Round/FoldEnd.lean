module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PassVals
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# The end of a fold (x86-64)

- `PassedCut.vals`: from `7538` to the free of the tasks' weights, with the next round's values;
- `EndCut`: past the last round (`8188`);
- `PassedCut.fin`: from `7538` over two frees and the layout's steps to `SwapCut (i + 1)` (`6060`), or to `EndCut`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Layer (TailState Rows)
open ToRound
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (WordsAt AddSpec addFrame)
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- **All rounds are done** (`8188`): the last table is in the half `h` of the scratch, its address at `584`, its size in RDX. Conditions not shown together. -/
structure EndCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (base : PackState)
    (tw : TailStateW) (ts : TailState) (padsW : Array WRow) (pads : Array ProverAsm.Model.KeccakGkr.Layer.Row) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 m
  rest : RdRest a m0 P x tw.bound m
  table : NewTab a m0 h tw padsW m
  dst : FW m0 m 584 (half a h).1.toNat
  rdx : reg m .rdx = BitVec.ofNat 64 (half a h).2
  bound : tw.bound = []
  model : RdModel a d a.claim.point.length x base tw ts padsW pads sp pf

/-- **The tasks' weights are freed** (`7933`). Conditions not shown together. -/
structure FreeA [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb : BitVec 64) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines ((pw, 24 * 2 ^ (tw.bound.length + 1)) :: P.blocks a.claim.point.length) sp pf pv σ 16 m
  keep : FoldU a i m0 P h x ch tw padsW pw eb m
  vals : ValOk (passV a i x ch tw padsW) 96 104 m0 m
  r15 : reg m .r15 = addrOf "free"

end

public section

section
variable [Host] {k S Si Sl : Nat} {rt : Runtime} {a : LayerArgs} {d i : Nat} {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW} {ts : TailState}
  {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {pw eb : BitVec 64} {st : MachineState}

/-- **The next round's values, and the first free.** -/
theorem PassedCut.vals (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hc : RdCore a i x base tw ts padsW pads) (hi : i < a.claim.point.length)
    (H : PassedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st.data) (hpc : st.pc = Host.addrOf (k + 7538)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7933) ∧ ∃ σ', FreeA rt S a i m0 lines P h x ch tw padsW sp pf pv σ' pw eb st'.data) st := by
  have hN : 24 * 2 ^ (taskPt a i tw ch).length ≤ 2 ^ 64 := by
    have h1 : eb.toNat + 24 * 2 ^ (taskPt a i tw ch).length ≤ 2 ^ 64 := KeptB.ok he H.pt.run (b := (eb, 24 * 2 ^ (taskPt a i tw ch).length)) (.inl (List.mem_cons_self ..))
    omega
  have hL := hc.foldLay hi ch
  have hK : ∀ b ∈ (pw, 24 * 2 ^ (tw.bound.length + 1)) :: allK a P, KeptB (a.call rt S m0) ((pw, 24 * 2 ^ (tw.bound.length + 1)) :: P.blocks a.claim.point.length) b := fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl (List.mem_cons_self ..)
    · exact allK_kept (fun b h ↦ List.mem_cons_of_mem _ h) b hb
  refine (H.evals hp he hpc).bind fun s1 ⟨H1, g1⟩ ↦ ?_
  have vals : Eventually (step1 Host.exe) (fun st' ↦ AtCall k (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ "free" 7933 st' ∧ FoldU a i m0 P h x ch tw padsW pw eb st'.data ∧ ValOk (passV a i x ch tw padsW) 96 104 m0 st'.data ∧
      reg st'.data .rdi = eb ∧ reg st'.data .r15 = addrOf "free") s1 := by
    by_cases h4 : 4 ≤ (nextL tw.layout (tw.bound ++ [ch])).m
    · refine H1.valsQ hp he (Nat.min_eq_right h4) ?_ hN g1
      by_contra hcn
      have h1 := hL.total
      have h2 : 1 ≤ (nextL tw.layout (tw.bound ++ [ch])).segments := by rcases hL.segs with h | h <;> omega
      have h3 := Nat.mul_le_mul h4 h2
      have : 2 ^ (a.claim.point.length - (i + 1)) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · refine H1.valsN hp he ?_ hN g1
      obtain ⟨b, hb⟩ := hL.pow
      have : b < 2 := by
        by_contra hb'
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ b by omega)
        omega
      rw [Nat.min_eq_left (by omega), hb]
      interval_cases b <;> simp
  refine vals.bind fun s2 ⟨A2, K2, V2, di2, r2⟩ ↦ ?_
  have A2' : AtCall k (a.call rt S m0) lines ([] ++ (eb, 24 * 2 ^ (taskPt a i tw ch).length) :: (pw, 24 * 2 ^ (tw.bound.length + 1)) :: P.blocks a.claim.point.length) sp pf pv σ "free" 7933 s2 := A2
  refine A2'.freeMid L he (.refl _) di2 fun s3 σ3 A3 K3 _ ↦ ?_
  have E3 : Eff (a.call rt S m0) ((pw, 24 * 2 ^ (tw.bound.length + 1)) :: allK a P) [(0, 16)] s2.data.dmem s3.data.dmem := K3.lst.eff fun b hb q hq ↦ by
    refine ⟨(foldK_kept (rt := rt) (S := S) (m0 := m0) (fun _ h ↦ h) b (List.mem_cons_of_mem _ hb)).keep he A2.run hq, fun hin ↦ ?_, id⟩
    rcases hK b hb with h' | h'
    · exact A2.run.head_off he h' hq hin
    · exact (A2.run.block_off he (List.mem_cons_self ..) hin).2.2 ⟨b, h', hq⟩
  exact .done _ ⟨A3.pc, σ3, A3.toBase, K2.eff (E3.mono (W' := [(0, 16)]) (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)) (by decide),
    V2.to (E3.fr (by decide)) (fun _ h ↦ fwSame (E3.fr (R := [(96, 104)]) (by decide)) (by decide) h) (fun _ h ↦ fwSame (E3.fr (R := [(104, 112)]) (by decide)) (by decide) h) (K3.regs .r12 rfl) (K3.regs .r13 rfl), (K3.regs .r15 rfl).trans r2⟩

/-- **The new layout's words**, at `7945` or past it. -/
theorem FreeA.next (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hb1 : tw.bound.length ≤ 1) (H : FreeA rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st.data) (hpc : st.pc = Host.addrOf (k + 7933)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', AtL k (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ' 7945 st' ∧ FoldU a i m0 P h x ch tw padsW pw eb st'.data ∧ ValOk (passV a i x ch tw padsW) 512 352 m0 st'.data ∧
      reg st'.data .rbx = BitVec.ofNat 64 a.claim.point.length) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hK : ∀ b ∈ (pw, 24 * 2 ^ (tw.bound.length + 1)) :: allK a P, KeptB (a.call rt S m0) ((pw, 24 * 2 ^ (tw.bound.length + 1)) :: P.blocks a.claim.point.length) b := fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl (List.mem_cons_self ..)
    · exact allK_kept (fun b h ↦ List.mem_cons_of_mem _ h) b hb
  have hp1 : 2 ^ (tw.bound.length + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp0 := Nat.two_pow_pos (tw.bound.length + 1)
  refine H.pt.walkS hp he hpc 7945 (fx := []) (w := []) (r := []) pbRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨H.r15, trivial⟩ trivial trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  simp only [toPB, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · have hc : decide ((fL 1528).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 7945)).toBitVec) = BitVec.ofNat 64 0) = true := W.conds (noE 1528, true) (by simp)
    rw [show (fL 1528).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 7945)).toBitVec) = _ from fl_eval (c := a.call rt S m0) H.keep.vec.1, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  have E1 : Eff (a.call rt S m0) ((pw, 24 * 2 ^ (tw.bound.length + 1)) :: allK a P) [(0, 16), (528, 536), (368, 376)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hK fun _ h ↦ no h
  have A1 : AtCall k (a.call rt S m0) lines ([] ++ (pw, 24 * 2 ^ (tw.bound.length + 1)) :: P.blocks a.claim.point.length) sp pf pv σ "free" 7945 s1 := ⟨p1, W.stop.1, W.stop.2⟩
  refine A1.freeMid L he (.refl _) ((W.regs (.rdi, fL 1536) (by simp)).trans (fl_eval64 (c := a.call rt S m0) H.keep.vec.2)) fun s2 σ2 A2 K2 _ ↦ ?_
  have E2 : Eff (a.call rt S m0) (allK a P) [(0, 16)] s1.data.dmem s2.data.dmem := K2.lst.eff fun b hb q hq ↦ by
    refine ⟨(hK b (List.mem_cons_of_mem _ hb)).keep he p1.run hq, fun hin ↦ ?_, id⟩
    rcases allK_kept (rt := rt) (S := S) (m0 := m0) (bl := P.blocks a.claim.point.length) (fun _ h ↦ h) b hb with h' | h'
    · exact p1.run.head_off he h' hq hin
    · exact (p1.run.block_off he (List.mem_cons_self ..) hin).2.2 ⟨b, h', hq⟩
  have E : Eff (a.call rt S m0) (allK a P) [(0, 16), (528, 536), (368, 376)] st.data.dmem s2.data.dmem := (E1.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)).trans (E2.mono (fun _ h ↦ h) (by decide))
  have mv : ∀ {o o' v : Nat}, (0, o + 16, fL o') ∈ [(0, 528, fL 96), (0, 368, fL 104)] → inR [(512, 520), (352, 360)] o 8 = true → FW m0 st.data o' v → FW m0 s2.data o v := fun {o o' v} h1 h2 h3 ↦ by
    have a1 := fw_of (c := a.call rt S m0) (W.wordS (r := 0) (o := o + 16) h1 rfl (fl_eval (c := a.call rt S m0) h3))
    rw [nat64 (ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 h3)] at a1
    exact fwSame (E2.fr (R := [(512, 520), (352, 360)]) (by decide)) h2 a1
  exact .done _ ⟨σ2, A2, H.keep.eff E (by decide), H.vals.to (E.fr (by decide)) (fun _ h ↦ mv (by simp) (by decide) h) (fun _ h ↦ mv (by simp) (by decide) h) ((K2.regs .r12 rfl).trans (W.keptS (by simp [keepRs])))
    ((K2.regs .r13 rfl).trans (W.keptS (by simp [keepRs]))), (K2.regs .rbx rfl).trans ((W.regs (.rbx, fL 152) (by simp)).trans (fl_eval (c := a.call rt S m0) H.keep.held.words1.nPoint))⟩

/-- **The new layout**, as the code computes it. -/
theorem lyS_eval {env : Env} {L : Rows} {bd : List E} (h1 : (fL 800).eval env = BitVec.ofNat 64 L.m) (h2 : (fL 288).eval env = BitVec.ofNat 64 L.live) (h3 : (fL 456).eval env = BitVec.ofNat 64 L.segments) (h4 : (fL 32).eval env = BitVec.ofNat 64 (L.m / 2))
    (b1 : L.m < 2 ^ 64) (b2 : L.live < 2 ^ 64) (b3 : L.segments < 2 ^ 64) (hb : bd.length = 1 ∨ bd.length = 2) :
    (lyS bd.length).1.eval env = BitVec.ofNat 64 (nextL L bd).m ∧ (lyS bd.length).2.1.eval env = BitVec.ofNat 64 (nextL L bd).live ∧ (lyS bd.length).2.2.eval env = BitVec.ofNat 64 (nextL L bd).segments ∧
      (nextL L bd).m < 2 ^ 64 ∧ (nextL L bd).live < 2 ^ 64 ∧ (nextL L bd).segments < 2 ^ 64 := by
  have nl : ∀ {L : Rows}, L.m < 2 ^ 64 → L.live < 2 ^ 64 → L.segments < 2 ^ 64 → L.next.m < 2 ^ 64 ∧ L.next.live < 2 ^ 64 ∧ L.next.segments < 2 ^ 64 := fun {L} h1 h2 h3 ↦ by
    unfold ProverAsm.Model.KeccakGkr.Layer.Rows.next
    split <;> dsimp only <;> omega
  obtain ⟨g1, g2, g3⟩ := nx_eval h1 h2 h3 b1 b2
  obtain ⟨k1, k2, k3⟩ := nl b1 b2 b3
  rcases bd with _ | ⟨c, _ | ⟨c', _ | ⟨c'', bd⟩⟩⟩
  · simp at hb
  · refine ⟨?_, g2, g3, k1, k2, k3⟩
    have e : (nxM (fL 800) (fL 456)).eval env = if decide ((fL 800).eval env = BitVec.ofNat 64 2) = true then (fL 456).eval env else BinOp.apply .shr .W64 ((fL 800).eval env) (BitVec.ofNat 64 1) := rfl
    show (if decide ((fL 800).eval env = BitVec.ofNat 64 2) = true then (fL 456).eval env else (fL 32).eval env) = BitVec.ofNat 64 L.next.m
    rw [h1, decNat b1 (by decide), h3, h4]
    unfold ProverAsm.Model.KeccakGkr.Layer.Rows.next
    by_cases h : L.m = 2
    · rw [decide_eq_true h, ite_eq_left h]; rfl
    · rw [decide_eq_false h, ite_eq_right h]; rfl
  · obtain ⟨q1, q2, q3⟩ := nx_eval g1 g2 g3 k1 k2
    exact ⟨q1, q2, q3, nl k1 k2 k3⟩
  · simp at hb

omit [Host] in
/-- **The fold's table and its layout.** -/
theorem foldW_table {v : E} : (foldW a i x.s tw padsW ch v).src = newRows x ch tw padsW ∧ (foldW a i x.s tw padsW ch v).layout = nextL tw.layout (tw.bound ++ [ch]) := by
  have e : (passW (basisAt x.s) x.s (roundData a x.s) (nextL tw.layout (tw.bound ++ [ch])) padsW (a.claim.point.drop (i + 2)) (foldWriteW (basisAt x.s) x.s tw.src tw.layout padsW (tw.bound ++ [ch]))).1 = newRows x ch tw padsW := by
    unfold passW newRows
    dsimp only
    split <;> rfl
  exact ⟨e, rfl⟩

/-- **The layout's steps, and the next round or the end.** -/
theorem FreeA.last (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hi : 4 ≤ i ∧ i < a.claim.point.length) (hc : RdCore a i x base tw ts padsW pads) (hd : drive (a.at_ d (i + 1)) a.sponge a.proof = some (nextSt x ch, sp, pf))
    (A : AtL k (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 7945 st) (K : FoldU a i m0 P h x ch tw padsW pw eb st.data) (V : ValOk (passV a i x ch tw padsW) 512 352 m0 st.data) (rbx : reg st.data .rbx = BitVec.ofNat 64 a.claim.point.length) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ ts',
      (st'.pc = Host.addrOf (k + 6060) ∧ SwapCut rt S a d (i + 1) m0 lines P (!h) (nextSt x ch) (packFold x.st ch) (foldW a i x.s tw padsW ch ((nextSt x ch).value a.claim)) ts' padsW pads sp pf pv σ st'.data) ∨
      (st'.pc = Host.addrOf (k + 8188) ∧ EndCut rt S a d m0 lines P (!h) (nextSt x ch) (packFold x.st ch) (foldW a i x.s tw padsW ch ((nextSt x ch).value a.claim)) ts' padsW pads sp pf pv σ st'.data)) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  obtain ⟨ts', hM⟩ := hc.fold hi.2 hd
  refine Eventually.mono ?_ fun _ h ↦ ⟨ts', h⟩
  have hbd : (tw.bound ++ [ch]).length = 1 ∨ (tw.bound ++ [ch]).length = 2 := by
    have := hc.bound_le
    rw [List.length_append, List.length_singleton]; omega
  have hpl := he.point_lt
  have hpl : 24 * a.claim.point.length ≤ 2 ^ 64 := hpl
  have T0 := K.held.table
  have hb : (P.bound, 48) ∈ P.blocks a.claim.point.length := by simp [Ptrs3.blocks]
  set env := sE st.data (a.call rt S m0) [] [] [(P.bound, 48)] (Host.addrOf (k + 0)).toBitVec with hEnv
  have lt : ∀ {o v : Nat}, FW m0 st.data o v → v < 2 ^ 64 := fun h ↦ ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 h
  have ev : ∀ {o v : Nat}, FW m0 st.data o v → (fL o).eval env = BitVec.ofNat 64 v := fun h ↦ fl_eval (c := a.call rt S m0) h
  have ev64 : ∀ {o : Nat} {v : BitVec 64}, FW m0 st.data o v.toNat → (fL o).eval env = v := fun h ↦ fl_eval64 (c := a.call rt S m0) h
  obtain ⟨l1, l2, l3, n1, n2, n3⟩ := lyS_eval (env := env) (L := tw.layout) (bd := tw.bound ++ [ch]) (ev T0.layout.1) (ev T0.layout.2.1) (ev T0.layout.2.2.1) (ev T0.layout.2.2.2) (lt T0.layout.1) (lt T0.layout.2.1) (lt T0.layout.2.2.1) hbd
  refine A.toBase.walkS hp he A.pc 0 (fx := []) (w := []) (r := [(P.bound, 48)]) (pcRun hbd) rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ no h) (fun b h ↦ List.mem_singleton.mp h ▸ A.run.block_reg he hb) .nil
    (fun _ h ↦ no h) trivial trivial trivial ⟨kn_fr (c := a.call rt S m0) (o := 696) (v := BitVec.ofNat 64 (tw.bound ++ [ch]).length) (by rw [nat64 (by omega)]; exact K.held.bound.1),
      kn_fr (c := a.call rt S m0) (o := 688) (v := (Sym.ptr 1 0).eval env) (by rw [show (Sym.ptr 1 0).eval env = P.bound from (BitVec.add_zero _).trans (Env.base_eq (n := 48) rfl)]; exact K.held.words4.bound.2), trivial⟩ trivial fun T hT s1 W p1 L1 ↦ ?_
  have tl : ∃ g, T = toPC (tw.bound ++ [ch]).length g := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    exact hT.elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨g, rfl⟩ := tl
  set tw' := foldW a i x.s tw padsW ch ((nextSt x ch).value a.claim) with htw
  have c1 : (!decide (a.claim.point.length < i + 1) && !decide (a.claim.point.length = i + 1)) = g := by
    have := W.conds (nlC, g) (by simp [toPC])
    have : (!decide (reg st.data .rbx < (fL 736).eval env) && !decide (reg st.data .rbx = (fL 736).eval env)) = g := this
    rw [rbx, ev K.idx, decNatLt (by omega) (by omega), decNat (by omega) (by omega)] at this
    exact this
  have E1 : Eff (a.call rt S m0) (allK a P) [(0, 16), (816, 824), (304, 312), (472, 480), (712, 720)] st.data.dmem s1.data.dmem := walk_eff he A.run L1 (allK_kept fun _ h ↦ h) fun _ h ↦ no h
  have w : ∀ {o v : Nat} {y : Sym}, (0, o + 16, y) ∈ (toPC (tw.bound ++ [ch]).length g).words → y.eval env = BitVec.ofNat 64 v → v < 2 ^ 64 → FW m0 s1.data o v := fun {o v y} h1 h2 h3 ↦ by
    have := fw_of (c := a.call rt S m0) (W.wordS (r := 0) h1 rfl h2)
    rwa [nat64 h3] at this
  have rest : RdRest a m0 P (nextSt x ch) [] s1.data := K.held.toRdRest.setB (E1.fr (by decide)) (E1.bls fun b hb ↦ by simp only [stayBl, allK, Ptrs3.blocks, Ptrs2.blocks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb ⊢; tauto)
    (w (o := 696) (y := .lit 0) (by simp [toPC]) rfl (by decide)) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (by decide)
  have hz := K.held.sizes
  have tab : NewTab a m0 (!h) tw' padsW s1.data := by
    have d1 : Same (FrB m0 [(64, 72), (160, 168), (1408, 1416)]) st.data.dmem s1.data.dmem := E1.fr (by decide)
    refine ⟨K.room, K.live, ⟨w (o := 800) (y := (lyS (tw.bound ++ [ch]).length).1) (by simp [toPC]) l1 n1, w (o := 288) (y := (lyS (tw.bound ++ [ch]).length).2.1) (by simp [toPC]) l2 n2, w (o := 456) (y := (lyS (tw.bound ++ [ch]).length).2.2) (by simp [toPC]) l3 n3⟩, ?_,
      ⟨fwSame d1 (by decide) T0.padWords.1, fwSame d1 (by decide) T0.padWords.2.1, fwSame d1 (by decide) T0.padWords.2.2⟩, rowsSame (E1.blk (b := (a.pads.1, 8 * a.pads.2)) (by simp [allK])) T0.padRows fun u hu ↦ ?_⟩
    · obtain ⟨t1, t2⟩ := foldW_table (a := a) (i := i) (x := x) (ch := ch) (v := (nextSt x ch).value a.claim) (tw := tw) (padsW := padsW)
      rw [htw, t1, t2]
      exact rowsSame (E1.blk (b := (a.table.1, 8 * a.table.2)) (by simp [allK])) K.rows fun u hu ↦ K.row_in hu
    · exact inRange_of_lt _ (show u < 8 * a.pads.2 by rw [hz.2]; omega)
  have g1 : FW m0 s1.data 584 (half a (!h)).1.toNat := fwSame (E1.fr (R := [(584, 592)]) (by decide)) (by decide) T0.dst.1
  have q1 : reg s1.data .rdx = BitVec.ofNat 64 (half a (!h)).2 := (W.regs (.rdx, fL 984) (by simp [toPC])).trans (ev T0.dst.2)
  cases g with
  | false =>
    have hlen : i + 1 = a.claim.point.length := by
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at c1
      omega
    rw [hlen] at hM
    exact .done _ (.inr ⟨W.stop, p1, rest, tab, g1, q1, rfl, hM⟩)
  | true =>
    have hlen : i + 1 < a.claim.point.length := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at c1
      omega
    obtain ⟨S1, hm, hl⟩ := W.raw
    have hl : ([(RegMm.mm0, 608), (.mm1, 640), (.mm2, 928), (.mm3, 896), (.mm4, 784), (.mm5, 864)].all fun p ↦ laneIs S1 p.1 0 (· = fL p.2) && laneIs S1 p.1 1 (· = fL (p.2 + 8))) = true := hl
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hl
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨d0, d1⟩, ⟨e0, e1⟩, ⟨f0, f1⟩⟩ := hl
    obtain ⟨hv, hqd⟩ := foldW_vals (a := a) (i := i) (x := x) (ch := ch) (v := (nextSt x ch).value a.claim) (tw := tw) (padsW := padsW)
    rw [← htw] at hv hqd
    have d2 : Same (FrB m0 [(192, 208), (256, 272), (512, 520), (352, 360), (704, 705), (672, 680), (448, 456), (848, 856), (656, 664)]) st.data.dmem s1.data.dmem := E1.fr (by decide)
    have ln : ∀ {r : RegMm} {o : Nat} {y : BitVec 64} {j : Nat}, laneIs S1 r j (· = fL o) = true → j < 8 → FW m0 st.data o y.toNat → lane64 (s1.data.zmms.get512 r) j = y := fun h1 h2 h3 ↦ lane_eq hm h2 h1 (ev64 h3)
    have s8 : ∀ {lo hi : Nat} {y : E}, SplitAt st.data.dmem (lf m0 lo) (lf m0 hi) y → FW m0 st.data lo (toF y).c0.toNat ∧ FW m0 st.data (lo + 8) (toF y).c1.toNat ∧ FW m0 st.data hi (toF y).c2.toNat := fun {lo hi y} h ↦ ⟨h.1, by have := h.2.1; rwa [lf8] at this, h.2.2⟩
    refine .done _ (.inl ⟨W.stop, p1, ⟨by omega, hlen⟩, rest, tab, ?_, (W.regs (.rax, fL 984) (by simp [toPC])).trans (ev T0.dst.2), (W.regs (.rcx, fL 584) (by simp [toPC])).trans (ev64 T0.dst.1), (W.regs (.r11, (lyS (tw.bound ++ [ch]).length).1) (by simp [toPC])).trans l1,
      (W.regs (.rsi, fL 736) (by simp [toPC])).trans (ev K.idx), (W.regs (.r15, fL 560) (by simp [toPC])).trans (ev64 K.held.words1.point), ?_, ?_, ?_, fun q hq ↦ ?_, hM⟩)
    · rw [Bool.not_not]; exact ⟨fwSame d2 (by decide) T0.src.1, fwSame d2 (by decide) T0.src.2⟩
    · rw [hqd]; exact fwSame d2 (by decide) V.flag
    · rw [hv]; exact V.v0.congr d2 (by decide) (by decide) (by decide)
    · rw [hv]; exact V.v1.congr d2 (by decide) (by decide) (by decide)
    · rw [hqd] at hq
      obtain ⟨q1, q2, q3, ⟨q4, q5, q6⟩, ⟨q7, q8, q9⟩, q10⟩ := V.quad q hq
      obtain ⟨x0, x1, x2⟩ := s8 q1; obtain ⟨y0, y1, y2⟩ := s8 q2; obtain ⟨z0, z1, z2⟩ := s8 q3; obtain ⟨t0, t1, t2⟩ := s8 q10
      exact ⟨⟨ln a0 (by decide) x0, ln a1 (by decide) x1, (W.regs (.rbx, fL 1216) (by simp [toPC])).trans (ev64 x2)⟩, ⟨_, fwSame d2 (by decide) y2, ln b0 (by decide) y0, ln b1 (by decide) y1, rfl⟩,
        ⟨_, fwSame d2 (by decide) z2, ln c0 (by decide) z0, ln c1 (by decide) z1, rfl⟩, ⟨ln d0 (by decide) q4, ln d1 (by decide) q5, (W.keptS (by simp [toPC, keepRs])).trans q6⟩,
        ⟨ln e0 (by decide) q7, ln e1 (by decide) q8, (W.keptS (by simp [toPC, keepRs])).trans q9⟩, ⟨ln f0 (by decide) t0, ln f1 (by decide) t1, (W.regs (.r9, fL 232) (by simp [toPC])).trans (ev64 t2)⟩⟩

/-- **A fold's end** (`7538`): the next round, or the last table. -/
theorem PassedCut.fin (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hi : 4 ≤ i ∧ i < a.claim.point.length) (hc : RdCore a i x base tw ts padsW pads)
    (hd : drive (a.at_ d (i + 1)) a.sponge a.proof = some (nextSt x ch, sp, pf)) (H : PassedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st.data) (hpc : st.pc = Host.addrOf (k + 7538)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ ts' σ',
      (st'.pc = Host.addrOf (k + 6060) ∧ SwapCut rt S a d (i + 1) m0 lines P (!h) (nextSt x ch) (packFold x.st ch) (foldW a i x.s tw padsW ch ((nextSt x ch).value a.claim)) ts' padsW pads sp pf pv σ' st'.data) ∨
      (st'.pc = Host.addrOf (k + 8188) ∧ EndCut rt S a d m0 lines P (!h) (nextSt x ch) (packFold x.st ch) (foldW a i x.s tw padsW ch ((nextSt x ch).value a.claim)) ts' padsW pads sp pf pv σ' st'.data)) st :=
  ((H.vals L hp he hc hi.2 hpc).bind fun _ ⟨g1, _, H1⟩ ↦ (H1.next L hp he hc.bound_le g1).bind fun _ ⟨σ2, A2, K2, V2, r2⟩ ↦ (FreeA.last hp he hi hc hd A2 K2 V2 r2).mono fun _ ⟨ts', h⟩ ↦ ⟨ts', σ2, h⟩)

end

end

#guard_axioms PassedCut.fin

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
