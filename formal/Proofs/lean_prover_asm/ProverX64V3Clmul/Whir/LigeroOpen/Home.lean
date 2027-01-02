module

public import ProverX64V3Clmul.Whir.Open.Contract
public import ProverAsm.Whir.Rec.Kit.Callee
import ProverAsm.Commit.X64.Rows.L0Call
import ProverAsm.Commit.X64.Keep.JStep
import ProverAsm.Commit.X64.Keep.Post
import ProverAsm.Commit.X64.RunLayers.Kit
import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: what its entry gives to the kit of the calls that dispatch

`ProverAsm/Whir/Rec/Kit` states a call that dispatches with a `ProverState` of the caller's. `open` has none: the lowest 288 bytes of its stack, which it does not use, stand for it (`kP`), and the kit's stack is the rest.

- `home`: the kit's entry.
- `roAt`: all that `open` reads, and its result, is data memory off all that `rows` may write.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Commit.X64.Rows (wordOf_usize codewordBuf_eq)
open ProverX64V3Clmul.Whir.Open
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The lowest bytes of the stack. -/
def kP (S : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 S

/-- **All that `open` reads or returns.** -/
def allRo [Kraken.Labels] (a : OpenArgs) (m : MachineData) : List (BitVec 64 × Nat) := a.regions m ++ tableRegions openTables ++ openRo

end

public section

theorem rsp_sub {m : MachineData} {S : Nat} (h : S ≤ (rspOf m).toNat) : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
  have := (rspOf m).isLt
  rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The stack by its addresses. -/
theorem stk_iff {m : MachineData} {S S' : Nat} (h : StackOk m S) (hS : S' ≤ S) {q : BitVec 64} : scratchRet m S' q ↔ (rspOf m).toNat - S' ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := by
  have h1 := h.1; have h2 := h.2.1
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
  omega

section
variable {S : Nat} {m : MachineData} {q : BitVec 64}

theorem kP_iff (h : StackOk m S) (hS : 336 ≤ S) : InRange (kP S m) proverStateBytes q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - S + 288 := by
  have h1 := h.1; have h2 := h.2.1
  unfold kP
  rw [inRange_iff (by rw [rsp_sub h1]; show _ + 288 ≤ _; omega), rsp_sub h1]

/-- Those bytes are stack. -/
theorem kP_stk (h : StackOk m S) (hS : 336 ≤ S) (hq : InRange (kP S m) proverStateBytes q) : scratchRet m S q :=
  (stk_iff h le_rfl).mpr (by have := (kP_iff h hS).mp hq; have := h.1; omega)

theorem stk_less (h : StackOk m S) (hq : scratchRet m (S - 288) q) : scratchRet m S q :=
  (stk_iff h le_rfl).mpr (by have := (stk_iff h (Nat.sub_le _ _)).mp hq; omega)

end

/-- A region off a stack is off a smaller one. -/
theorem OffStack.less {m : MachineData} {S S' : Nat} (h : StackOk m S) (hS : S' ≤ S) {b : BitVec 64} {n : Nat} (ho : OffStack m S b n) : OffStack m S' b n := by
  have h1 := h.1; have h2 := h.2.1
  refine ⟨ho.1, ?_⟩
  have := ho.2
  unfold Apart at this ⊢
  rw [rsp_sub h1] at this
  rw [rsp_sub (by omega)]
  omega

theorem gotApart_bytes [Kraken.Labels] {b : BitVec 64} {n : Nat} (h : ∀ q, InRange b n q → GotApart q 1) : GotApart b n := fun l hl i hi hq ↦ h _ hq l hl i hi (inRange_self (by decide))

theorem mapped_bytes {d : DataMem} {b : BitVec 64} {xs : List UInt8} (h : BytesAt d b xs) : Mapped d b xs.length := fun i hi ↦ by rw [h i hi]; rfl

theorem mapped_ks {d : DataMem} {b : BitVec 64} {xs : List K} (h : KsAt d b xs) : Mapped d b (8 * xs.length) := by
  have := mapped_bytes h.2
  rwa [ProverAsm.Commit.X64.RunLayers.length_flatMap_toBytes] at this

/-- **The buffer of a codeword that is kept.** -/
theorem cw_buf {d : DataMem} {p : BitVec 64} {N s n : Nat} {lane : Nat → Array K} {msg : List K} (h : CodewordAt d p N s n lane msg) (ht : UsizeAt d p 0 ∨ UsizeAt d p 1) (hn : 0 < n) :
    ∃ w xs, CodewordBuf d p = some (w, 8 * List.length (α := K) xs) ∧ KsAt d w xs ∧ 0 < xs.length := by
  have key : ∀ {t w} {xs : List K}, UsizeAt d p t → t ≠ 2 → VecKAt d (off p 48) w xs → 0 < xs.length → ∃ w xs, CodewordBuf d p = some (w, 8 * List.length (α := K) xs) ∧ KsAt d w xs ∧ 0 < xs.length := by
    intro t w xs h0 ht hv hx
    obtain ⟨⟨cap, -, h8, h16, -⟩, hk⟩ := hv
    have e1 : off (off p 48) 8 = off p 56 := by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e2 : off (off p 48) 16 = off p 64 := by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e1] at h8
    rw [e2] at h16
    exact ⟨w, xs, codewordBuf_eq h0 ht h8 h16, hk, hx⟩
  obtain ⟨-, -, -, deep, maxG, -, -, -, -, h8⟩ := h
  rcases h8 with ⟨h0, w, hw⟩ | ⟨h0, w, xs, hw, hx, -⟩ | ⟨h0, -⟩
  · exact key h0 (by decide) hw (by rw [List.length_ofFn]; exact Nat.mul_pos (Nat.two_pow_pos _) hn)
  · exact key h0 (by decide) hw hx
  · rcases ht with ht | ht <;> exact absurd ((wordOf_usize h0).symm.trans (wordOf_usize ht)) (by decide)

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m : MachineData}

/-- **The kit's entry.** -/
theorem home (h : OpenPre rt S σ T pool wp cell sc a m) (hS : 336 ≤ S) : Home rt (S - 288) σ T pool wp (sc.tbs 0) cell sc [] (kP S m) m := by
  have hst := h.rt.1
  have h1 := hst.1; have h2 := hst.2.1
  have less := fun q ↦ stk_less (q := q) hst
  have kp := fun q ↦ kP_stk (q := q) hst hS
  have smap : ∀ q, scratchRet m S q → (m.dmem.get? q).isSome := fun q hq ↦ mapped_in hst.2.2 hq
  have sown : ∀ q, scratchRet m S q → ¬ σ.own q := h.rt.2.2.2.1
  have sgot : ∀ q, scratchRet m S q → GotApart q 1 := fun q hq l hl i hi hx ↦ h.rt.2.2.2.2.2 l hl i hi (by
    have : InRange q 1 (gotAddr l + BitVec.ofNat 64 i) := hx
    unfold InRange at this
    rwa [show gotAddr l + BitVec.ofNat 64 i = q by bv_omega])
  have hcell : sc.tbs 0 + addrOf workerIdDtpoffLabel = cell := h.ready.1.2.2.2.2.1.symm
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h.bytes _ (.inl rfl)
  rw [hcell] at b7
  have ps1 : ∀ {q}, InRegions ((kP S m, proverStateBytes) :: []) q → scratchRet m S q := fun ⟨r, hr, hq⟩ ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact kp _ hq
  have ps2 : ∀ {q}, InRegions (sc.regions T ++ (kP S m, proverStateBytes) :: []) q → InRegions (sc.regions T) q ∨ scratchRet m S q := fun ⟨r, hr, hq⟩ ↦
    (List.mem_append.mp hr).imp (fun hr ↦ ⟨r, hr, hq⟩) fun hr ↦ ps1 ⟨r, hr, hq⟩
  have sh := h.shared.2.2.2.1
  have shn : ∀ q, DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q → ¬ InRegions (sc.regions T) q := fun q hq ⟨r, hr, hin⟩ ↦ (sh q hq).2.2.2 ⟨r, List.mem_append_left _ hr, hin⟩
  exact
    { rt := ⟨⟨by omega, h2, fun i hi ↦ smap _ (less _ (inRange_lt' hi))⟩, h.rt.2.1, h.rt.2.2.1, fun q hq ↦ sown q (less q hq), h.rt.2.2.2.2.1, fun l hl i hi hq ↦ h.rt.2.2.2.2.2 l hl i hi (less _ hq)⟩
      align := h.rule.1
      ready := h.ready
      live := fun _ hb ↦ absurd hb List.not_mem_nil
      psMap := fun i hi ↦ smap _ (kp _ (inRange_lt' hi))
      regs := fun r hr ↦ by
        obtain rfl := List.mem_singleton.mp hr
        refine ⟨⟨by unfold NoWrap kP; rw [rsp_sub h1]; show _ + 288 ≤ _; omega, ?_⟩, fun i hi ↦ sown _ (kp _ (inRange_lt' hi)), gotApart_bytes fun q hq ↦ sgot q (kp q hq)⟩
        unfold Apart kP
        rw [rsp_sub h1, rsp_sub (by omega)]
        show _ + 288 ≤ _ ∨ _
        omega
      apart := fun _ hb ↦ absurd hb List.not_mem_nil
      scr := fun q hq hx ↦ h.dispatch.2.1 q hq (ps1 hx)
      scrStack := fun q hq hx ↦ h.dispatch.2.1 q hq (less q hx)
      shared := fun q hq ↦ ⟨fun hx ↦ (sh q hq).1 (less q hx), (sh q hq).2.1, fun hx ↦ (ps2 hx).elim (shn q hq) (sh q hq).1⟩
      got := fun q hq ↦ (sh q hq).2.2.1
      wraps := ⟨h.shared.2.1, h.shared.2.2.1⟩
      threadRo := fun ht q hq ↦ by
        obtain ⟨t1, t2, t3, t4, -⟩ := h.shared.2.2.2.2.1 ht q hq
        exact ⟨fun hx ↦ t1 (less q hx), t2, t3, fun hx ↦ (ps2 hx).elim t4 t1⟩
      start := h.shared.2.2.2.2.2
      task0 := h.dispatch.2.2.2.2
      taskMap := b1
      taskOwn := b2
      taskOff := ⟨fun hx ↦ b4 (less _ hx), fun hx ↦ (ps2 hx).elim b5 b4⟩
      taskPool := ⟨fun hx ↦ b7 (.inl (.inl hx)), fun ht ↦ (h.ready.2.2.2.1 ht).1⟩ }

/-- The regions of the call are data memory. -/
theorem regions_mapped (h : OpenPre rt S σ T pool wp cell sc a m) : ∀ r ∈ a.regions m, Mapped m.dmem r.1 r.2 := fun r hr ↦ by
  unfold OpenArgs.regions at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((rfl | rfl | rfl | rfl) | hr) | rfl | rfl | rfl
  · exact h.result
  · exact h.witness.mapped
  · intro i hi
    have hi : i < 8 * a.qs.length := hi
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt (h.queries.2 (i / 8) (by omega))).1 (i % 8) (Nat.mod_lt _ (by decide))
    rwa [show (off a.q (8 * (i / 8)) : BitVec 64) = a.q + BitVec.ofNat 64 (8 * (i / 8)) from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this
  · exact fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  · obtain ⟨w, xs, e, hk, -⟩ := cw_buf h.witness.codeword h.witness.tag (by decide)
    rw [e] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact mapped_ks hk
  · exact mapped_ks h.witness.ntt.1.2
  · have := mapped_ks h.witness.ntt.2.2
    rw [ProverAsm.Commit.X64.RunLayers.length_nttTables, show 8 * (768 * a.N) = tableBytes * a.N by show _ = 6144 * a.N; omega] at this
    exact this
  · have := mapped_bytes h.witness.tree.2.1.2
    rw [ProverAsm.Commit.X64.Finish.length_flatMap_digest] at this
    exact this

/-- **All that `open` reads, and its result, is data memory off all that `rows` may write.** -/
theorem roAt (h : OpenPre rt S σ T pool wp cell sc a m) (hS : 336 ≤ S) : RoAt (S - 288) σ T pool wp (sc.tbs 0) cell sc [] (kP S m) m (allRo a m) := by
  have H := home h hS
  have hst := h.rt.1
  have h1 := hst.1; have h2 := hst.2.1
  have hcell : sc.tbs 0 + addrOf workerIdDtpoffLabel = cell := h.ready.1.2.2.2.2.1.symm
  have sh := h.shared.2.2.2.1
  have sw : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by unfold NoWrap; rw [rsp_sub h1]; omega
  have ro : ∀ r ∈ openRo, 0 < r.2 ∧ NoWrap r.1 r.2 := fun r hr ↦ by
    unfold openRo at hr
    rcases List.mem_append.mp hr with hr | hr
    · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨Nat.succ_pos 15, h.index.1.2.1⟩
      · exact ⟨Nat.succ_pos 15, h.index.2.2.1⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact ⟨Nat.succ_pos _, (h.vtables w hw).2⟩
  have hoff : ∀ r ∈ allRo a m, OffStack m S r.1 r.2 ∧ GotApart r.1 r.2 := fun r hr ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨(h.apart.1.1 r hr).1, (h.apart.1.1 r hr).2.2⟩
      · exact ⟨(h.apart.2.1 r hr).1, (h.apart.2.1 r hr).2.2⟩
    · refine ⟨⟨(ro r hr).2, Fragment.apart_of_disjoint (ro r hr).1 (Nat.succ_pos _) (ro r hr).2 sw fun q hq ↦ (h.bytes q (.inr ⟨r, hr, hq⟩)).2.2.2.1⟩, gotApart_bytes fun q hq ↦ (h.bytes q (.inr ⟨r, hr, hq⟩)).2.2.1⟩
  have nostk : ∀ {q r}, r ∈ allRo a m → InRange r.1 r.2 q → ¬ scratchRet m S q := fun hr hq hx ↦ not_both_of_apart (hoff _ hr).1.2 (hoff _ hr).1.1 sw hq hx
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ⟨OffStack.less hst (Nat.sub_le _ _) (hoff r hr).1, (hoff r hr).2⟩, fun q ⟨r, hr, hq⟩ ↦ ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact regions_mapped h r hr
      · exact (h.rodata r (List.mem_append_left _ hr)).1
    · exact fun i hi ↦ (h.bytes _ (.inr ⟨r, hr, inRange_lt' hi⟩)).1
  · have ns := nostk hr hq
    have noP : ¬ InRegions ((kP S m, proverStateBytes) :: []) q := fun ⟨r, hr, hin⟩ ↦ by
      obtain rfl := List.mem_singleton.mp hr
      exact ns (kP_stk hst hS hin)
    have fin : ¬ σ.own q → ¬ InRegions (sc.regions T) q → ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q) → ¬ σ.own q ∧ ¬ InRegions (sc.regions T ++ (kP S m, proverStateBytes) :: []) q ∧
        ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q) ∧ q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel := fun f1 f2 f3 ↦
      ⟨f1, fun ⟨r, hr, hin⟩ ↦ (List.mem_append.mp hr).elim (fun hr ↦ f2 ⟨r, hr, hin⟩) fun hr ↦ noP ⟨r, hr, hin⟩, f3, fun e ↦ h.inTask ⟨r, hr, e ▸ hq⟩⟩
    rcases List.mem_append.mp hr with hr | hr
    · have ho : ¬ σ.own q := by
        have key : ∀ i < r.2, ¬ σ.own (off r.1 i) := (List.mem_append.mp hr).elim (fun hr ↦ (h.apart.1.1 r hr).2.1) fun hr ↦ (h.apart.2.1 r hr).2.1
        have := key _ hq
        unfold off at this
        rwa [eq_add_off] at this
      exact fin ho (fun hx ↦ h.scratches q hx ⟨r, hr, hq⟩) fun hx ↦ (sh q hx).2.2.2 ⟨r, List.mem_append_right _ hr, hq⟩
    · obtain ⟨-, b2, -, -, b5, -, b7⟩ := h.bytes q (.inr ⟨r, hr, hq⟩)
      rw [hcell] at b7
      exact fin b2 b5 b7

end

end

end ProverX64V3Clmul.Whir.LigeroOpen
