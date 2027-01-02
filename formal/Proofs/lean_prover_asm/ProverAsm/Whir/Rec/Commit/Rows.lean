module

public import ProverAsm.Whir.Rec.Commit.EncodeBack
import ProverX64V3Clmul.Ntt.Transform.Whole
import ProverAsm.Heavy

/-!
# The encode with a gathered pass: the call of `transform` (x86-64)

- `rowArgs`: the call's arguments. `rows_plain`: the clauses of its precondition that are not of the sink.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The arguments of `transform`**: the window's record at 400 over the codeword's buffer `w`, the source's record at 288, the message in the polynomial's buffer `q`. -/
def rowArgs [Kraken.Labels] (m0 : MachineData) (L rate : Nat) (w q : BitVec 64) (p : Array E) : TransformArgs where
  N := L + rate
  win := fr m0 400
  w := w
  numNtts := 48
  firstRow := 0
  windowRows := 2 ^ (L + rate)
  start := rate
  src := fr m0 288
  msgPtr := q
  msg := rowsAsLanes (polyWords p) 48 (2 ^ L)
  nLanes := 48
  sink := recSink m0

/-- The regions of the call's arguments. -/
def rowRegs (m0 : MachineData) (L rate : Nat) (w q ev tb' : BitVec 64) (p : Array E) : List (BitVec 64 × Nat) :=
  [(fr m0 3136, 48), (fr m0 400, 40), (w, 8 * (2 ^ (L + rate) * 48)), (fr m0 288, 32), (q, 8 * (3 * p.size)), (fr m0 1504, 48), (ev, 8 * (nttEvals (L + rate)).length), (tb', tableBytes * (L + rate))]

/-- **The registers and the words of the frame at the call.** -/
structure RowCall [Kraken.Labels] (m0 : MachineData) (L rate : Nat) (w q : BitVec 64) (p : Array E) (m : MachineData) : Prop where
  rdi : reg m .rdi = fr m0 3136
  rsi : reg m .rsi = fr m0 1504
  rdx : reg m .rdx = fr m0 400
  rcx : (reg m .rcx).toNat = rate
  r8 : reg m .r8 = fr m0 288
  r9 : reg m .r9 = fr m0 136
  v0 : FrWord m0 0 (addrOf sinkL).toNat m
  w400 : FrWord m0 400 w.toNat m
  w408 : FrWord m0 408 (2 ^ (L + rate) * 48) m
  w416 : FrWord m0 416 48 m
  w424 : FrWord m0 424 0 m
  w288 : FrWord m0 288 2 m
  w296 : FrWord m0 296 q.toNat m
  w304 : FrWord m0 304 (3 * p.size) m

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {L rate c : Nat} {p : Array E} {w q ev tb' : BitVec 64}

local notation "taken" => a.owned ++ a.psBufs.blocks

theorem row_regions (hp : p.size = 2 ^ (L + 4)) : (rowArgs m0 L rate w q p).regions (fr m0 3136) (fr m0 1504) ev tb' = rowRegs m0 L rate w q ev tb' p := by
  have h : (rowsAsLanes (polyWords p) 48 (2 ^ L)).length = 3 * p.size := by
    rw [rowsAsLanes, List.length_ofFn, hp, Nat.pow_add]
    omega
  simp only [TransformArgs.regions, rowArgs, nttRegions, rowRegs, h, List.cons_append, List.nil_append]

/-- The blocks that the call's arguments are in. -/
structure RowBlocks (L rate c : Nat) (p : Array E) (w q ev tb' : BitVec 64) (own : List (BitVec 64 × Nat)) : Prop where
  heldW : (w, 8 * (2 ^ (L + rate) * 48)) ∈ own
  heldQ : (q, c) ∈ own
  heldEv : (ev, 8 * (nttEvals (L + rate)).length) ∈ own
  heldTb : (tb', tableBytes * (L + rate)) ∈ own
  size : 24 * p.size ≤ c
  nodup : [(w, 8 * (2 ^ (L + rate) * 48)), (q, c), (ev, 8 * (nttEvals (L + rate)).length), (tb', tableBytes * (L + rate))].Nodup

theorem rows_place (hB : RowBlocks L rate c p w q ev tb' own) : ∀ r ∈ rowRegs m0 L rate w q ev tb' p, Place m0 own r := fun r hr ↦ by
  simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨3136, rfl, show 3136 + 48 + 48 ≤ recFrame by decide⟩
  · exact .inl ⟨400, rfl, show 400 + 40 + 48 ≤ recFrame by decide⟩
  · exact .inr ⟨_, hB.heldW, rfl, Nat.le_refl _⟩
  · exact .inl ⟨288, rfl, show 288 + 32 + 48 ≤ recFrame by decide⟩
  · exact .inr ⟨_, hB.heldQ, rfl, by have := hB.size; show 8 * (3 * p.size) ≤ c; omega⟩
  · exact .inl ⟨1504, rfl, show 1504 + 48 + 48 ≤ recFrame by decide⟩
  · exact .inr ⟨_, hB.heldEv, rfl, Nat.le_refl _⟩
  · exact .inr ⟨_, hB.heldTb, rfl, Nat.le_refl _⟩

theorem rows_apart (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) taken a.ps m0 σ' lines' own m) (hS : recFrame + 8 ≤ S) (hp0 : 0 < p.size) (hB : RowBlocks L rate c p w q ev tb' own) :
    (rowRegs m0 L rate w q ev tb' p).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧ ∀ r ∈ rowRegs m0 L rate w q ev tb' p, 0 < r.2 := by
  have live0 : ∀ b ∈ own, 0 < b.2 := fun b hb ↦ (hk.la.2.2 _ (hk.own.live _ hb)).2.2.2.2.1
  have l1 := live0 _ hB.heldW
  have l2 := live0 _ hB.heldEv
  have l3 := live0 _ hB.heldTb
  have s0 : 0 < 8 * (3 * p.size) := by omega
  have s1 : 8 * (3 * p.size) ≤ c := by have := hB.size; omega
  have hnd := hB.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hnd
  have FF : ∀ {o n o' n' : Nat}, o + n ≤ recFrame → o' + n' ≤ recFrame → (o + n ≤ o' ∨ o' + n' ≤ o) → Apart (fr m0 o) n (fr m0 o') n' := fun h1 h2 h3 ↦ apart_frame H hk hS h1 h2 h3
  have FW : ∀ {o n : Nat}, o + n + 48 ≤ recFrame → 0 < n → Apart (fr m0 o) n w (8 * (2 ^ (L + rate) * 48)) := fun h1 h2 ↦ apart_held H hk hS h1 h2 hB.heldW l1 (Nat.le_refl _)
  have FQ : ∀ {o n : Nat}, o + n + 48 ≤ recFrame → 0 < n → Apart (fr m0 o) n q (8 * (3 * p.size)) := fun h1 h2 ↦ apart_held H hk hS h1 h2 hB.heldQ s0 s1
  have FE : ∀ {o n : Nat}, o + n + 48 ≤ recFrame → 0 < n → Apart (fr m0 o) n ev (8 * (nttEvals (L + rate)).length) := fun h1 h2 ↦ apart_held H hk hS h1 h2 hB.heldEv l2 (Nat.le_refl _)
  have FT : ∀ {o n : Nat}, o + n + 48 ≤ recFrame → 0 < n → Apart (fr m0 o) n tb' (tableBytes * (L + rate)) := fun h1 h2 ↦ apart_held H hk hS h1 h2 hB.heldTb l3 (Nat.le_refl _)
  refine ⟨?_, fun r hr ↦ ?_⟩
  · simp only [rowRegs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨FF (by decide) (by decide) (by decide), FW (by decide) (by decide), FF (by decide) (by decide) (by decide), FQ (by decide) (by decide), FF (by decide) (by decide) (by decide), FE (by decide) (by decide), FT (by decide) (by decide)⟩,
      ⟨FW (by decide) (by decide), FF (by decide) (by decide) (by decide), FQ (by decide) (by decide), FF (by decide) (by decide) (by decide), FE (by decide) (by decide), FT (by decide) (by decide)⟩,
      ⟨(FW (o := 288) (n := 32) (by decide) (by decide)).symm, apart_blocks hk hB.heldW hB.heldQ n1 l1 (Nat.le_refl _) s0 s1, (FW (o := 1504) (n := 48) (by decide) (by decide)).symm, apart_blocks hk hB.heldW hB.heldEv n2 l1 (Nat.le_refl _) l2 (Nat.le_refl _),
        apart_blocks hk hB.heldW hB.heldTb n3 l1 (Nat.le_refl _) l3 (Nat.le_refl _)⟩,
      ⟨FQ (by decide) (by decide), FF (by decide) (by decide) (by decide), FE (by decide) (by decide), FT (by decide) (by decide)⟩,
      ⟨(FQ (o := 1504) (n := 48) (by decide) (by decide)).symm, apart_blocks hk hB.heldQ hB.heldEv n4 s0 s1 l2 (Nat.le_refl _), apart_blocks hk hB.heldQ hB.heldTb n5 s0 s1 l3 (Nat.le_refl _)⟩,
      ⟨FE (by decide) (by decide), FT (by decide) (by decide)⟩, apart_blocks hk hB.heldEv hB.heldTb n6 l2 (Nat.le_refl _) l3 (Nat.le_refl _)⟩
  · simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact l1
    · exact Nat.succ_pos _
    · exact s0
    · exact Nat.succ_pos _
    · exact l2
    · exact l3

/-- A word of the frame as the contracts write it. -/
private theorem fr_usize' {m : MachineData} {o v : Nat} (h : FrWord m0 o v m) (hv : v < 2 ^ 64) : UsizeAt m.dmem (fr m0 o) v := ProverAsm.Bus.X64.usizeAt_of_wordAt h hv

theorem got_one {b q : BitVec 64} {n : Nat} (h : GotApart b n) (hq : InRange b n q) : GotApart q 1 := fun l hl i hi hx ↦ by
  exact h l hl i hi (by rw [ProverX64V3Clmul.Mle.FillTab.eq_of_inRange_one hx]; exact hq)

private theorem memR : (fr m0 3136, 48) ∈ rowRegs m0 L rate w q ev tb' p := by simp [rowRegs]

private theorem memWin : (fr m0 400, 40) ∈ rowRegs m0 L rate w q ev tb' p := by simp [rowRegs]

private theorem memW : (w, 8 * (2 ^ (L + rate) * 48)) ∈ rowRegs m0 L rate w q ev tb' p := by simp [rowRegs]

private theorem memS : (fr m0 288, 32) ∈ rowRegs m0 L rate w q ev tb' p := by simp [rowRegs]

theorem off_frame (m0 : MachineData) (o o' : Nat) : off (fr m0 o) o' = fr m0 (o + o') := by unfold off fr; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The stack argument at the call is the frame's first word. -/
theorem arg_frame (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) taken a.ps m0 σ' lines' own m) (hS : recFrame + 8 ≤ S) : off (rspOf m) 8 = fr m0 0 := by
  have h1 := H.rsp
  have h2 := frame_nat H hk hS (o := 0) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [h2.1, off, toNat_add_ofNat _ _ (by rw [h2.2]; omega), h2.2]
  omega

/-- **What the call's caller keeps**: a read-only byte, the stack argument and `IN_TASK` are off all that `transform` may write. -/
theorem rows_bytes (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) taken a.ps m0 σ' lines' own m)
    (hSr : Sr + (recFrame + 8) ≤ S) (hB : RowBlocks L rate c p w q ev tb' own) (r8 : reg m .r8 = fr m0 288) :
    (∀ q', InRegions encRo q' → CallerByte Sr σ' T pool wp cell { sc with lines := lines' } (rowArgs m0 L rate w q p) m q' ∧ q' ≠ tb + addrOf inTaskDtpoffLabel) ∧
      (∀ q', InRange (off (rspOf m) 8) 8 q' → CallerByte Sr σ' T pool wp cell { sc with lines := lines' } (rowArgs m0 L rate w q p) m q' ∧ q' ≠ tb + addrOf inTaskDtpoffLabel) ∧
      CallerByte Sr σ' T pool wp cell { sc with lines := lines' } (rowArgs m0 L rate w q p) m (tb + addrOf inTaskDtpoffLabel) ∧
      ∀ r ∈ rowRegs m0 L rate w q ev tb' p, ¬ InRange r.1 r.2 (tb + addrOf inTaskDtpoffLabel) := by
  have H := home_of hE hI htb
  have hS : recFrame + 8 ≤ S := by omega
  have h48 : 48 ≤ S := Nat.le_trans (by decide) hS
  have h8 : 8 ≤ recFrame + 8 := by decide
  have RE := enc_ro hE hI
  have hlent := place_lent H hk hSr (rows_place (m0 := m0) hB)
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk.task_now H (fun hx ↦ hI.inTaskOff (.inl hx)) h8 hSr
  have hsp0 := arg_frame H hk hS
  obtain ⟨a1, a2, a3⟩ := frame_lent H hk hSr (o := 0) (n := 8) (by decide)
  have harg : Lent S Sr a.ps own m0 m [(fr m0 0, 8)] := fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨a1, a3⟩
  have ro : ∀ q', InRegions encRo q' → CallerByte Sr σ' T pool wp cell { sc with lines := lines' } (rowArgs m0 L rate w q p) m q' ∧ q' ≠ tb + addrOf inTaskDtpoffLabel := fun q' hq' ↦ by
    obtain ⟨-, x1, x2, x3, x4, x5⟩ := RE.now H hk hq'
    have x6 : ∀ r ∈ rowRegs m0 L rate w q ev tb' p, ¬ InRange r.1 r.2 q' := fun r hr hx ↦ hlent.ro H hk RE ⟨r, hr, hx⟩ hq'
    have x7 := x6 _ memW
    have x8 := x6 _ memS
    refine ⟨⟨x1, x2, ?_, fun hx ↦ x5 (stk_ret H (hk.callee_ret H h8 hSr hx)), x3, ?_, x7, x4⟩, (RE.free _ hq').2.2.2⟩
    · obtain ⟨r, hr, hx⟩ := hq'
      exact got_one (RE.off r hr).2 hx
    · rw [r8]
      exact x8
  have lentB : ∀ r ∈ rowRegs m0 L rate w q ev tb' p, ¬ InRange r.1 r.2 (tb + addrOf inTaskDtpoffLabel) := fun r hr hx ↦ (hlent.now H hk h48 ⟨r, hr, hx⟩).2.2.2.2.1 rfl
  have lb : ∀ r ∈ [(fr m0 0, 8)], ∀ q', InRange r.1 r.2 q' → ∀ r' ∈ rowRegs m0 L rate w q ev tb' p, ¬ InRange r'.1 r'.2 q' := fun r hr q' h1 r' hr' h2 ↦ by
    obtain rfl := List.mem_singleton.mp hr
    have hs := frame_stk H hS (o := 0) (n := 8) (by decide) h1
    simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false] at hr'
    have fo : ∀ o n, 8 ≤ o → o + n ≤ recFrame → ¬ InRange (fr m0 o) n q' := fun o n ho hn hx ↦
      ProverAsm.Runtime.not_both_of_apart (apart_frame H hk hS (o := 0) (n := 8) (o' := o) (n' := n) (by decide) hn (.inl ho)) a1 (by have := frame_nat H hk hS (o := o) (by omega); have := H.rsp; show (fr m0 o).toNat + n ≤ 2 ^ 64; omega) h1 hx
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fo 3136 48 (by decide) (by decide) h2
    · exact fo 400 40 (by decide) (by decide) h2
    · exact hk.own_stk H hB.heldW h2 hs
    · exact fo 288 32 (by decide) (by decide) h2
    · exact hk.own_stk H hB.heldQ (Nat.lt_of_lt_of_le h2 (by have := hB.size; show 8 * (3 * p.size) ≤ c; omega)) hs
    · exact fo 1504 48 (by decide) (by decide) h2
    · exact hk.own_stk H hB.heldEv h2 hs
    · exact hk.own_stk H hB.heldTb h2 hs
  have argB : ∀ q', InRange (off (rspOf m) 8) 8 q' → CallerByte Sr σ' T pool wp cell { sc with lines := lines' } (rowArgs m0 L rate w q p) m q' ∧ q' ≠ tb + addrOf inTaskDtpoffLabel := fun q' hq' ↦ by
    rw [hsp0] at hq'
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := harg.now H hk h48 ⟨_, List.mem_singleton_self _, hq'⟩
    have y1 := lb _ (List.mem_singleton_self _) q' hq' _ memW
    have y2 := lb _ (List.mem_singleton_self _) q' hq' _ memS
    refine ⟨⟨mapped_in a2 hq', x1, fun l hl i hi hx ↦ x6 l hl i hi (ProverX64V3Clmul.Mle.FillTab.eq_of_inRange_one hx).symm, x4, x2, ?_, y1, x3⟩, x5⟩
    rw [r8]
    exact y2
  have itB : CallerByte Sr σ' T pool wp cell { sc with lines := lines' } (rowArgs m0 L rate w q p) m (tb + addrOf inTaskDtpoffLabel) := by
    have y1 := lentB _ memW
    have y2 := lentB _ memS
    refine ⟨k1, k2, hI.inTaskGot, k3, k4, ?_, y1, k5⟩
    rw [r8]
    exact y2
  exact ⟨ro, argB, itB, lentB⟩

/-- The window's record and the source's. -/
theorem rows_records (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) taken a.ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S) (hN : L + rate ≤ 48) (hL : L + 4 ≤ 52)
    (hp : p.size = 2 ^ (L + 4)) (hB : RowBlocks L rate c p w q ev tb' own) (hw8 : w.toNat % 8 = 0) (hes : EsAt m.dmem q p.toList) (hC : RowCall m0 L rate w q p m) :
    WindowAt m.dmem (fr m0 400) w (2 ^ (L + rate) * 48) 48 0 ∧ RowsSource (rowArgs m0 L rate w q p) (polyWords p) m.dmem := by
  have hw := hk.la.2.2 _ (hk.own.live _ hB.heldW)
  have hpw48 : 2 ^ (L + rate) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) hN
  have hp30 : p.size ≤ 2 ^ 52 := hp ▸ Nat.pow_le_pow_right (by decide) hL
  have hwin : WindowAt m.dmem (fr m0 400) w (2 ^ (L + rate) * 48) 48 0 := by
    refine ⟨fr_usize' hC.w400 w.isLt, ?_, ?_, ?_, fun i hi ↦ ?_, ?_, hw8, ?_⟩
    · rw [off_frame]; exact fr_usize' hC.w408 (by omega)
    · rw [off_frame]; exact fr_usize' hC.w416 (by decide)
    · rw [off_frame]; exact fr_usize' hC.w424 (by decide)
    · obtain rfl : i = 0 := by omega
      rw [off_frame]
      have := (frame_lent H hk hSr (o := 432) (n := 8) (by decide)).2.1 0 (by decide)
      exact this
    · exact hw.2.1
    · exact hw.1
  have hsrc : RowsSource (rowArgs m0 L rate w q p) (polyWords p) m.dmem := by
    refine ⟨fr_usize' hC.w288 (by decide), ?_, ?_, ?_, message_ks hes⟩
    · show UsizeAt _ (off (fr m0 288) 8) q.toNat
      rw [off_frame]; exact fr_usize' hC.w296 q.isLt
    · show UsizeAt _ (off (fr m0 288) 16) _
      rw [off_frame, polyWords_len]; exact fr_usize' hC.w304 (by omega)
    · show Mapped _ (off (fr m0 288) 24) 8
      rw [off_frame]; exact (frame_lent H hk hSr (o := 312) (n := 8) (by decide)).2.1
  exact ⟨hwin, hsrc⟩

/-- **The clauses of the call's precondition that are not of the sink.** -/
theorem rows_plain (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) taken a.ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S) (hN : L + rate ≤ 48) (hr : 1 ≤ rate) (hp : p.size = 2 ^ (L + 4))
    (hplan : rate < planDeepStart T (L + rate) 48 rate ∧ planDeepStart T (L + rate) 48 rate < L + rate) (hB : RowBlocks L rate c p w q ev tb' own) (hw8 : w.toNat % 8 = 0) (hntt : NttAt m.dmem (fr m0 1504) ev tb' (L + rate))
    (hes : EsAt m.dmem q p.toList) (hC : RowCall m0 L rate w q p m) :
    RowsPlain rt Sr σ' T pool wp cell { sc with lines := lines' } (rowArgs m0 L rate w q p) (polyWords p) ev tb' m := by
  have H := home_of hE hI htb
  have hS : recFrame + 8 ≤ S := by omega
  have h48 : 48 ≤ S := Nat.le_trans (by decide) hS
  have h8 : 8 ≤ recFrame + 8 := by decide
  have RE := enc_ro hE hI
  have R : RoAt S σ T pool wp tb cell sc taken a.ps m0 (tableRegions transformTables) := RE.sub fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have hpos : ∀ r ∈ (tableRegions transformTables : List (BitVec 64 × Nat)), 0 < r.2 := fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact transform_pos t ht
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := enc_data hE hI H hk h8 hSr
  have hp0 : 0 < p.size := hp ▸ Nat.two_pow_pos _
  have hpl := rows_place (m0 := m0) hB
  have hlent := place_lent H hk hSr hpl
  obtain ⟨hpw, hpos'⟩ := rows_apart (m := m) H hk hS hp0 hB
  have z : ∀ r ∈ rowRegs m0 L rate w q ev tb' p, ¬ r.2 = 0 := fun r hr ↦ Nat.ne_of_gt (hpos' r hr)
  have hreg : (rowArgs m0 L rate w q p).regions (reg m .rdi) (reg m .rsi) ev tb' = rowRegs m0 L rate w q ev tb' p := by rw [hC.rdi, hC.rsi]; exact row_regions hp
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk.task_now H (fun hx ↦ hI.inTaskOff (.inl hx)) h8 hSr
  have hX : Scratches.tbs { sc with lines := lines' } 0 + addrOf inTaskDtpoffLabel = tb + addrOf inTaskDtpoffLabel := congrArg (· + addrOf inTaskDtpoffLabel) htb
  have hit : m.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some 0 := by
    have := hk.inTask.byte (i := 0) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hraw := hE.pre.2.2.2.2.1.1.1.1
  have hlenw : (polyWords p).length = 2 ^ (L + rate - rate) * 48 := by rw [polyWords_len, hp, Nat.add_sub_cancel, Nat.pow_add]; omega
  have hsp0 := arg_frame H hk hS
  obtain ⟨a1, a2, a3⟩ := frame_lent H hk hSr (o := 0) (n := 8) (by decide)
  obtain ⟨rdi, rsi, rdx, rcx, r8, r9, v0, -⟩ := id hC
  obtain ⟨ro, argB, itB, lentB⟩ := rows_bytes hE hI htb hk hSr hB r8
  obtain ⟨hwin, hsrc⟩ := rows_records H hk hSr hN (by omega) hp hB hw8 hes hC
  have roS : ∀ {r : BitVec 64 × Nat}, r ∈ callerRo → r ∈ encRo := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have hsr : ((addrOf sinkL + BitVec.ofNat 64 vtableCall, 8) : BitVec 64 × Nat) ∈ encRo := List.mem_append_right _ (List.mem_singleton_self _)
  have hvr : ∀ v ∈ transformVtables, ((addrOf v.1 + BitVec.ofNat 64 vtableCall, 8) : BitVec 64 × Nat) ∈ encRo := fun v hv ↦ roS (vtable_ro hv)
  have mr : ∀ {r : BitVec 64 × Nat}, r ∈ rowRegs m0 L rate w q ev tb' p → Mapped m.dmem r.1 r.2 := fun hr ↦ place_map H hk hSr (hpl _ hr)
  have late : ∀ q', ¬ (DispatchReads pool wp T cell m.dmem q' ∨ WorkerMem σ' wp T sc.tbs m.dmem q') → ¬ PoolMem pool wp T m.dmem q' ∧ (2 ≤ T → ¬ LateMem σ' T sc.tbs q') := fun q' h ↦
    ⟨fun hx ↦ h (.inl (.inl hx)), fun h2 hx ↦ h (.inr (hx.elim (fun hx ↦ .inr ⟨h2, hx⟩) fun ⟨i, _, hi, hin⟩ ↦ .inl ⟨i, hi, .inr hin⟩))⟩
  have hscr : ScratchPre T { sc with lines := lines' } (rowRegs m0 L rate w q ev tb' p ++ tableRegions transformTables) := hlent.scratchPre H hk h48 R
  have apA : ∀ {o n : Nat}, 8 ≤ o → o + n ≤ recFrame → Apart (off (rspOf m) 8) 8 (fr m0 o) n := fun h1 h2 ↦ by rw [hsp0]; exact apart_frame H hk hS (by decide) h2 (.inl h1)
  have hres := mr memR
  have hrec := mr memWin
  exact {
    message := ⟨hlenw, by show rowsAsLanes (polyWords p) 48 (2 ^ L) = rowsAsLanes (polyWords p) 48 (2 ^ (L + rate - rate)); rw [Nat.add_sub_cancel], rfl, by show 0 < 48; decide⟩
    whole := ⟨rfl, rfl⟩
    plan := hplan
    df := hk.df
    align := (hk.rule H (by decide) hS).1
    runtime := hk.rtPre H h8 hSr
    poolReady := hk.ready
    tables := t1
    vtables := t2
    ntt := by rw [rsi]; exact hntt
    win := rdx
    window := hwin
    start := rcx
    rate := ⟨hr, Nat.le_add_left _ _, by show L + rate ≤ 63; omega⟩
    src := r8
    source := hsrc
    sink := r9
    sinkNe := fun h ↦ by
      have h3 := frame_nat H hk hS (o := 136) (by decide)
      have h4 := congrArg BitVec.toNat h
      change (fr m0 136).toNat = 0 at h4
      have := H.rsp
      omega
    arg := by rw [hsp0]; exact a2
    sinkVt := by
      show wordOf m.dmem (off (rspOf m) (8 * 1)) 8 = _
      rw [show 8 * 1 = 8 from rfl, hsp0]
      exact v0.2
    sinkSlot := t3
    result := by rw [rdi]; exact hres
    regions := by rw [hreg]; exact hlent.regionsRo H hk h48 h8 hSr (fun r hr h ↦ absurd h (z r hr)) hpw R hpos fun r hr h ↦ absurd h (z r hr)
    scratch := by rw [hreg]; exact hscr
    panic := by rw [hreg]; exact hlent.panicFree H hk h48 h8 hSr hraw R
    rodata := fun r hr ↦ (List.mem_append.mp hr).elim (R.rodataSafe H hk r) (hk.panicSafe H r)
    shared := by rw [hreg]; exact hlent.sharedApart H hk h48 h8 hSr R
    dispatchOff := ⟨fun _ hx ↦ hk.scr_stack H h8 hSr hx, fun h2 v hv q' hq' ↦ by
      have h := (ro q' ⟨_, hvr v hv, hq'⟩).1
      exact ⟨h.own, h.stack, h.scr, h.source, (late q' h.pool).1, (late q' h.pool).2 h2⟩⟩
    slotOff := fun q' hq' ↦ by
      have h := (ro q' ⟨_, hsr, hq'⟩).1
      exact ⟨h.stack, h.own, h.got, h.scr, h.pool⟩
    slotArgs := fun q' hq' ↦ by
      have h := ro q' ⟨_, hsr, hq'⟩
      exact ⟨h.1.window, h.1.source, by rw [hX]; exact h.2⟩
    vtWindow := fun v hv q' hq' ↦ (ro q' ⟨_, hvr v hv, hq'⟩).1.window
    inTask := by rw [hX]; exact hit
    caller := by
      rw [hX]
      exact {
        arg := fun q' hq' ↦ (argB q' hq').1
        argSource := by rw [r8]; exact apA (by decide) (by decide)
        argResult := by rw [rdi]; exact apA (by decide) (by decide)
        inTask := itB
        itArg := fun hx ↦ (argB _ hx).2 rfl
        itArgs := fun ev' tb'' hN hx ↦ by
          rw [rsi] at hN
          obtain ⟨rfl, rfl⟩ := ProverX64V3Clmul.Ntt.Transform.ntt_unique hN hntt
          rw [hreg] at hx
          rcases inRegions_append.mp hx with ⟨r, hr, hx⟩ | hx
          · exact lentB r hr hx
          · exact (R.free _ hx).2.2.2 rfl
        itRo := fun _ ↦ hI.inTaskRo
        ro := fun r hr q' hq' ↦ ro q' ⟨r, roS hr, hq'⟩
        inTaskIndex := t4
        scratchIndex := t5
        table := t6
        record := hrec
        lanes := by show 48 ≤ 4096; decide
        msgNe := (hk.la.2.2 _ (hk.own.live _ hB.heldQ)).2.2.1
        winNe := (hk.la.2.2 _ (hk.own.live _ hB.heldW)).2.2.1
        dtpoff := hE.jobs.2.2.2.2.2.2.2.2.2.1
        cxa := hE.jobs.2.2.2.2.2.2.2.2.2.2 } }

end

end

#guard_axioms rows_plain

end ProverAsm.Whir.Rec.Commit
