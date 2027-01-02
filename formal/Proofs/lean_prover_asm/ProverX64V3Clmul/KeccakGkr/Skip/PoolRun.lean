module

public import ProverX64V3Clmul.KeccakGkr.Skip.PoolBody
public import ProverX64V3Clmul.KeccakGkr.Skip.PoolModel
public import ProverX64V3Clmul.KeccakGkr.Skip.Assembly
public import ProverX64V3Clmul.Runtime.Ghost.Front
public import ProverX64V3Clmul.Runtime.Ghost.Fail
public import ProverX64V3Clmul.Runtime.Ghost.Bound
import ProverAsm.Heavy

/-!
# A claim of the skip phase on the pool, in its own bytes (x86-64)

`skipRuns`: `SkipRuns`. A claim's first segment ends at `__tls_get_addr` (`entry_call`). Then it looks at its worker's slot (`slot_run`). On a full slot it runs to its return
(`pool_body`). On an empty one it makes the slot's blocks in its ghost memory (`empty_front`, in the run `claimCfg`), which is a walk in the machine (`ghost_alloc`) that writes no
byte of the slot (`AllocGo.front`); at a failed call it stops (`FailAt.lift`); with all the blocks it stores the slot's words (`slot_store`) and runs to its return.

- `Cx`: what a claim finds at its entry. `slotEnd_of`, `end_stable`: its end. `uniform`: one number of segment ends for all states.
- `full_go`, `empty_go`: the claim after `__tls_get_addr`, on a full and on an empty slot.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Placed
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- What claim `c` reads outside its stack, on the thread whose block of thread-local storage is at `tb`. -/
abbrev CR [Kraken.Labels] (tb : BitVec 64) (E : SkipEnv) (M : SkipModel) (V : WitLayer.WitV) (c : Claim) : BitVec 64 → Prop := RdNum True tb (SkipRs E M V c)

/-- What it writes there: its worker's slot, and the blocks that the slot holds at its entry `m`. -/
abbrev CW [Kraken.Labels] (E : SkipEnv) (M : SkipModel) (m : MachineData) (c : Claim) : BitVec 64 → Prop :=
  (skipSlots E M).Wr (fun c ↦ InRange (slotAddr E c.worker) 32) m c

/-- **What claim `c` finds at its entry `m`**, after the claims `ks` of its worker. -/
structure Cx [Kraken.Labels] (rt : Runtime) (S S' : Nat) (tb : BitVec 64) (E : SkipEnv) (M : SkipModel) (V : WitLayer.WitV) (e : DataMem) (c : Claim)
    (ks : List Claim) (m : MachineData) : Prop where
  inn : SkipIn rt S S' E M V e
  cl : ClaimOf M.T M.tasks c
  rdi : reg m .rdi = E.env
  rsi : (reg m .rsi).toNat = c.start
  rdx : (reg m .rdx).toNat = c.stop
  stack : StackOk m S
  align : (rspOf m).toNat % 16 = 8
  off : ∀ p, scratchRet m S p → ¬ SkipB E M V p
  df : m.df = false
  got : GotSeen m S
  num : NumSeen S (SkipB E M V) tb c.worker m
  map : ∀ q, SkipB E M V q → (m.dmem.get? q).isSome
  hole : HoleUnmapped m.dmem
  same : ∀ q, SkipR E M V q → m.dmem.get? q = e.get? q
  past : (skipSlots E M).I c.worker ks m.dmem
  held : HeldOk S (CR tb E M V c) (InRange (slotAddr E c.worker) 32) m ((skipSlots E M).H c.worker m.dmem)

/-- **The claim's memory `d` after a call**: its own bytes off its stack are as at its entry, with its return address, and its stack is data memory. -/
structure Kp [Kraken.Labels] (S : Nat) (tb : BitVec 64) (E : SkipEnv) (M : SkipModel) (V : WitLayer.WitV) (c : Claim) (m : MachineData) (d : DataMem) : Prop where
  keep : ∀ q, AllocRd S (CR tb E M V c) (CW E M m c) m [] q → ¬ scratchRet m S q → d.get? q = m.dmem.get? q
  stk : ∀ q, scratchRet m S q → (d.get? q).isSome
  ret : ∀ i < 8, d.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i)

/-- The claim's run while it holds the blocks `bs`. -/
abbrev CC [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (E : SkipEnv) (M : SkipModel) (V : WitLayer.WitV) (c : Claim) (m : MachineData)
    (bs : List (BitVec 64 × Nat)) : ProverAsm.Runtime.X64.Conf :=
  ProverAsm.Runtime.X64.Conf.claim rt (AllocRd S (CR tb E M V c) (CW E M m c) m bs) (AllocWr S (CW E M m c) m bs)

/-- The claim's walk, `n` segment ends before its last segment, from `st`. -/
abbrev Go [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (E : SkipEnv) (M : SkipModel) (V : WitLayer.WitV) (c : Claim) (m : MachineData) (stop : MachineState → Prop)
    (n : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  AllocGo rt S tb (CR tb E M V c) (CW E M m c) m (SlotMid (skipSlots E M) c.worker ((skipSlots E M).H c.worker m.dmem)) stop
    (SlotEnd (skipSlots E M) (fun _ _ _ ↦ True) c m) n bs st

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {tb : BitVec 64} {E : SkipEnv} {M : SkipModel} {V : WitLayer.WitV} {e : DataMem} {c : Claim} {ks : List Claim} {m : MachineData}

theorem Cx.jB (x : Cx rt S S' tb E M V e c ks m) {q : BitVec 64} (h : SkipRs E M V c q) : SkipB E M V q := h.imp_right (x.inn.line_slots x.cl.2.2)

theorem Cx.rOff (x : Cx rt S S' tb E M V e c ks m) {q : BitVec 64} (h : CR tb E M V c q) : ¬ scratchRet m S q := fun hs ↦
  h.elim (fun h ↦ x.off q hs (x.jB h)) fun h ↦ x.num.stack q h.2 hs

theorem Cx.wOff (x : Cx rt S S' tb E M V e c ks m) {q : BitVec 64} (h : CW E M m c q) : ¬ scratchRet m S q := fun hs ↦
  h.elim (fun h ↦ x.off q hs (x.jB (.inr h))) fun ⟨b, hb, h⟩ ↦ (x.held.each b hb).2.2.2.2.2 q h (.inr (.inr (.inl hs)))

theorem Cx.rMap (x : Cx rt S S' tb E M V e c ks m) {q : BitVec 64} (h : CR tb E M V c q) : (m.dmem.get? q).isSome :=
  h.elim (fun h ↦ x.map q (x.jB h)) fun h ↦ Mapped.isSome_of_inRange x.num.word.1 h.2

/-- The frame is on the claim's stack. -/
theorem Cx.frm (x : Cx rt S S' tb E M V e c ks m) : (frm m).toNat % 32 = 0 ∧ (frm m).toNat + 33944 ≤ (rspOf m).toNat ∧ (rspOf m).toNat ≤ (frm m).toNat + 33960 ∧
    (frm m - 8#64).toNat = (frm m).toNat - 8 ∧ (∀ p, InRange (frm m - 8#64) 33896 p → scratchRet m S p) ∧ 33968 + S' ≤ S ∧ S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hS : 33968 + S' ≤ S := x.inn.room
  have h1 := x.stack.1
  have h2 := x.stack.2.1
  obtain ⟨a1, a2, a3⟩ := frm_toNat (m := m) (by omega) x.align
  have a4 : (Skip.frm m - 8#64).toNat = (Skip.frm m).toNat - 8 := by bv_omega
  refine ⟨a1, a2, a3, a4, fun p hp ↦ ?_, hS, h1, h2⟩
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
  rw [scratchRet_iff h1 h2]
  omega

/-- **The claim's return**, from its slot. `hnext`: the state that it went on from is one that the slot's earlier claims left. -/
theorem slotEnd_of (x : Cx rt S S' tb E M V e c ks m) {bs : List (BitVec 64 × Nat)} {st : MachineState} {mst : SkipBlock × (ℕ → ℕ → BitVec 64)} (h1 : st.pc = retOf m)
    (h2 : rspOf st.data = rspOf m + 8#64) (h3 : ∀ r, calleeSaved r = true → reg st.data r = reg m r) (h4 : st.data.df = false)
    (hH : SlotHolds E c.worker (M.claim mst c) st.data.dmem) (hnext : ∀ ks', (skipSlots E M).I c.worker ks' m.dmem → Alike M.ws mst (M.after ks'))
    (hnew : ∀ b ∈ (slotPlace st.data.dmem E c.worker).blocks, b ∈ (skipSlots E M).H c.worker m.dmem ∨ b ∈ bs)
    (hold : ∀ b ∈ (skipSlots E M).H c.worker m.dmem, b ∈ (slotPlace st.data.dmem E c.worker).blocks) :
    SlotEnd (skipSlots E M) (fun _ _ _ ↦ True) c m bs st := by
  refine ⟨h1, h2, h3, h4, ⟨trivial, ?_, fun ks' hI ↦ ⟨fun h ↦ absurd h (by simp), fun _ ↦ ⟨hH.full, ?_⟩⟩⟩, ?_⟩
  · rw [skipSlots_full hH.full]; exact hnew
  · rw [after_append]
    exact hH.of_same (claim_congr x.inn.inv.enough (hnext ks' hI) c)
  · rw [skipSlots_full hH.full]; exact hold

/-- The claim's end, in a memory with the same bytes of its own. -/
theorem end_stable (x : Cx rt S S' tb E M V e c ks m) (bs : List (BitVec 64 × Nat)) (st : MachineState) (d' : DataMem)
    (h : SlotEnd (skipSlots E M) (fun _ _ _ ↦ True) c m bs st) (hd : ∀ q, AllocRd S (CR tb E M V c) (CW E M m c) m bs q → d'.get? q = st.data.dmem.get? q) :
    SlotMid (skipSlots E M) c.worker ((skipSlots E M).H c.worker m.dmem) bs d' ∧
      SlotEnd (skipSlots E M) (fun _ _ _ ↦ True) c m bs ⟨{ st.data with dmem := d' }, st.pc⟩ := by
  obtain ⟨h1, h2, h3, h4, ⟨-, h5, h6⟩, h7⟩ := h
  have ha : ∀ q, (skipSlots E M).V c.worker q ∨ InWords ((skipSlots E M).H c.worker st.data.dmem) q → d'.get? q = st.data.dmem.get? q := fun q hq ↦ hd q (by
    rcases hq with hq | ⟨b, hb, hq⟩
    · exact .inr (.inl (.inl hq))
    · exact (h5 b hb).elim (fun hb ↦ .inr (.inl (.inr ⟨b, hb, hq⟩))) fun hb ↦ .inr (.inr (.inr (.inr ⟨b, hb, hq⟩))))
  have e := x.inn.use.blocks c.worker _ _ ha
  refine ⟨⟨fun b hb ↦ e ▸ h7 b hb, fun b hb ↦ h5 b (e ▸ hb)⟩, h1, h2, h3, h4, ⟨trivial, fun b hb ↦ h5 b (e ▸ hb), fun ks' hI ↦ x.inn.use.keep _ _ _ _ (h6 ks' hI) ha⟩, fun b hb ↦ ?_⟩
  show b ∈ (skipSlots E M).H c.worker d'
  rw [e]
  exact h7 b hb

end

section
variable [Host] {k kL : Nat} {rt : Runtime} {S S' : Nat} {tb : BitVec 64} {E : SkipEnv} {M : SkipModel} {V : WitLayer.WitV} {e : DataMem} {c : Claim} {ks : List Claim} {m : MachineData}
  {stop : MachineState → Prop}

/-- **One number of segment ends for all states.** -/
theorem uniform (x : Cx rt S S' tb E M V e c ks m) {P : MachineState → Prop} (h : ∀ st, P st → ∃ n, Go rt S tb E M V c m stop n [] st) :
    ∃ N, ∀ st, P st → Go rt S tb E M V c m stop N [] st := by
  refine state_bdd (fun st n ↦ P st → Go rt S tb E M V c m stop n [] st) (fun st n j h hp ↦ .moreMid (end_stable x) j n _ _ (h hp)) fun st ↦ ?_
  by_cases hp : P st
  · exact (h st hp).imp fun _ h _ ↦ h
  · exact ⟨0, fun h ↦ absurd h hp⟩

/-- **The memory that the claim's proof speaks of**: the claim's stack as in `d`, and everything else as at its entry, the runtime's GOT slots included. -/
theorem exists_own (x : Cx rt S S' tb E M V e c ks m) {d : DataMem} (h : Kp S tb E M V c m d) : ∃ d' : DataMem, (∀ q, scratchRet m S q → d'.get? q = d.get? q) ∧
    (∀ q, ¬ scratchRet m S q → d'.get? q = m.dmem.get? q) ∧ (∀ q, AllocRd S (CR tb E M V c) (CW E M m c) m [] q → d.get? q = d'.get? q) ∧
    StackOk { m with dmem := d' } S ∧ ∀ l ∈ runtimeSyms, WordAt d' (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  classical
  obtain ⟨d', hd⟩ := exists_mem fun q ↦ if scratchRet m S q then d.get? q else m.dmem.get? q
  have h1 : ∀ q, scratchRet m S q → d'.get? q = d.get? q := fun q hq ↦ by rw [hd, ite_eq_left hq]
  have h2 : ∀ q, ¬ scratchRet m S q → d'.get? q = m.dmem.get? q := fun q hq ↦ by rw [hd, ite_eq_right hq]
  refine ⟨d', h1, h2, fun q hq ↦ ?_, ⟨x.stack.1, x.stack.2.1, fun i hi ↦ ?_⟩, fun l hl ↦ (x.got.1 l hl).1.of_agree fun i hi ↦ h2 _ fun hs ↦ x.got.2 _ hs l hl i hi (by simp [InRange])⟩
  · by_cases hs : scratchRet m S q
    · exact (h1 q hs).symm
    · rw [h2 q hs]; exact h.keep q hq hs
  · have hs : scratchRet m S (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := inRange_ofNat hi (by have := x.stack.1; have := x.stack.2.1; omega)
    show (d'.get? (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i)).isSome
    rw [h1 _ hs]
    exact h.stk _ hs

/-- What `slot_run` reads. -/
theorem Cx.slotIn (x : Cx rt S S' tb E M V e c ks m) {st : MachineState} (h4 : AtSlot k E m tb st) (hk : Kp S tb E M V c m st.data.dmem) :
    SlotIn { E with cell := tb + addrOf workerIdDtpoffLabel } M.T c.worker c.stop (Skip.frm m) st.data.dmem := by
  obtain ⟨-, hF1, -, hF8, hfr, hS, hS0, htop⟩ := x.frm
  have hI := x.inn.inv.noCell x.inn.empty
  obtain ⟨hNenv, hNview, hNrun, -, -, -, -, -, -, -, -, -, -, hNslots, -⟩ := hI.noWrap
  have hag : ∀ q, SkipR E M V q → st.data.dmem.get? q = e.get? q := fun q hq ↦ (hk.keep q (.inl (.inl (.inl hq))) (x.rOff (.inl (.inl hq)))).trans (x.same q hq)
  have hMR : ∀ {a : BitVec 64} {n : Nat}, n ≤ 2 ^ 64 → (∀ p, InRange a n p → SkipR E M V p) → Mapped st.data.dmem a n := fun hn hR i hi ↦ by
    have h := hR _ (inRange_ofNat hi hn)
    rw [hag _ h]
    exact hI.mapped _ h
  have hW0 : ∀ {a : BitVec 64} {n v : Nat}, 8 ≤ n → n ≤ 2 ^ 64 → (∀ p, InRange a n p → SkipR E M V p) → WordAt e a 8 v → WordAt st.data.dmem a 8 v :=
    fun ho hn hR h ↦ h.of_agree fun i hi ↦ hag _ (hR _ (inRange_ofNat (by omega) hn))
  have hT : M.T < 2 ^ 64 := by unfold NoWrap at hNslots; omega
  have hview2 : WordAt e (E.view + BitVec.ofNat 64 16) 8 M.T := by
    have := hI.view 2 (by decide)
    change WordAt e (E.view + BitVec.ofNat 64 16) 8 (BitVec.ofNat 64 M.T).toNat at this
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT] at this
  have hl : ∀ q, InRange (slotAddr E c.worker) 32 q → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ hk.keep q (.inr (.inl (.inl hq))) (x.wOff (.inl hq))
  have hj : ∀ p, InRange (Skip.frm m - 8#64) 33896 p → ∀ {q}, SkipRs E M V c q → p = q → False := fun p hp q hq e ↦ x.rOff (.inl hq) (e ▸ hfr p hp)
  exact
    { frM := fun i hi ↦ hk.stk _ (hfr _ (inRange_add (by decide) hi))
      frN := by omega
      stop := by rw [← x.rdx]; exact h4.stop
      view := ⟨hW0 (by decide) (by decide) (fun _ h ↦ .view h) (hI.view.zero' (by decide)),
        WordAt.of_region hag (n := 24) (o := 8) (by decide) (by decide) (fun _ h ↦ .view h) (hI.view 1 (by decide)),
        WordAt.of_region hag (n := 24) (o := 16) (by decide) (by decide) (fun _ h ↦ .view h) hview2⟩
      viewM := hMR (by decide) fun _ h ↦ .view h
      viewN := hNview
      run := WordAt.of_region hag (n := 16) (o := 8) (by decide) (by decide) (fun _ h ↦ .env h) (hI.env 1 (by decide))
      envM := hMR (by decide) fun _ h ↦ .env h
      envN := hNenv
      fold := WordAt.of_region hag (n := 24) (o := 16) (by decide) (by decide) (fun _ h ↦ .run h) hI.run.2
      runM := hMR (by decide) fun _ h ↦ .run h
      runN := hNrun
      cell := x.num.word.of_agree fun i hi ↦ by
        have h : CR tb E M V c (tb + addrOf workerIdDtpoffLabel + BitVec.ofNat 64 i) := .inr ⟨trivial, inRange_ofNat hi (by decide)⟩
        exact hk.keep _ (.inl h) (x.rOff h)
      cellN := x.num.noWrap
      wT := x.cl.2.2
      T64 := hT
      slotM := fun i hi ↦ by
        have h : InRange (slotAddr E c.worker) 32 (slotAddr E c.worker + BitVec.ofNat 64 i) := inRange_ofNat hi (by decide)
        show (st.data.dmem.get? (slotAddr E c.worker + BitVec.ofNat 64 i)).isSome
        rw [hl _ h]
        exact x.map _ (x.jB (.inr h))
      slotN := slotAddr_noWrap hNslots x.cl.2.2
      apart := fun p h ↦ ⟨fun h' ↦ hj p h (.inl (.view h')) rfl, fun h' ↦ hj p h (.inl (.env h')) rfl, fun h' ↦ hj p h (.inl (.run h')) rfl,
        fun h' ↦ x.rOff (.inr ⟨trivial, h'⟩) (hfr p h), fun h' ↦ hj p h (.inr h') rfl⟩ }

/-- The pushes and the claim's end, in a memory with the same stack. -/
theorem AtSlot.stack (x : Cx rt S S' tb E M V e c ks m) {st : MachineState} (h : AtSlot k E m tb st) {d : DataMem} (hd : ∀ q, scratchRet m S q → d.get? q = st.data.dmem.get? q) :
    Saves m d ∧ WordAt d (Skip.frm m + 248#64) 8 c.stop := by
  obtain ⟨-, hF1, hF2, hF8, hfr, hS, hS0, htop⟩ := x.frm
  refine ⟨h.saves.of_same (by omega) fun p hp ↦ hd p ?_, ?_⟩
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by bv_omega)] at hp
    rw [scratchRet_iff hS0 htop]
    have : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
    omega
  · rw [← x.rdx]
    refine h.stop.of_agree fun i hi ↦ hd _ (hfr _ ?_)
    rw [show Skip.frm m + 248#64 + BitVec.ofNat 64 i = Skip.frm m - 8#64 + BitVec.ofNat 64 (256 + i) by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; congr 1; bv_omega]
    exact inRange_add (by decide) (by omega)

/-- The claim at `b43` or `b7`, after `slot_run` from `st4`. -/
structure At5 (k : Nat) (E : SkipEnv) (m : MachineData) (c : Claim) (b : Nat) (st4 st : MachineState) : Prop where
  mem : st.data.dmem = st4.data.dmem
  pc : st.pc = Host.addrOf (k + b)
  rsp : rspOf st.data = frm m
  rdi : reg st.data .rdi = BitVec.ofNat 64 c.start
  r14 : (reg st.data .r14).toNat = c.start
  r12 : reg st.data .r12 = slotAddr E c.worker
  r13 : reg st.data .r13 = E.fold
  rcx : reg st.data .rcx = E.run
  rbp : reg st.data .rbp = rspOf m - 8#64
  df : st.data.df = false

/-- **The worker's slot**, in the claim's own bytes. -/
theorem slot_seg (x : Cx rt S S' tb E M V e c ks m) (hp : Placed code k) {st : MachineState} (h4 : AtSlot k E m tb st) (hk : Kp S tb E M V c m st.data.dmem) :
    Eventually (CC rt S tb E M V c m []).tr
      (fun st5 ↦ SlotFull m.dmem E c.worker ∧ At5 k E m c b43Offset st st5 ∨ ¬ SlotFull m.dmem E c.worker ∧ At5 k E m c b7Offset st st5) st := by
  obtain ⟨-, hF1, -, hF8, hfr, hS, hS0, htop⟩ := x.frm
  have hf : SlotFull st.data.dmem E c.worker ↔ SlotFull m.dmem E c.worker := slotFull_eq fun q hq ↦ hk.keep q (.inr (.inl (.inl hq))) (x.wOff (.inl hq))
  refine (slot_run (C := CC rt S tb E M V c m []) hp h4.pc (x.slotIn h4 hk) h4.rsp h4.rbx h4.r15 (by rw [h4.rax]; rfl) (fun p h ↦ ⟨.inr (.inr (.inl (hfr p h))), .inr (.inl (hfr p h))⟩) fun p h ↦ ?_).monoR
    fun st5 ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ ↦ ?_
  · rcases h with h | h | h | h | h
    exacts [.inl (.inl (.inl (.view h))), .inl (.inl (.inl (.env h))), .inl (.inl (.inl (.run h))), .inl (.inr ⟨trivial, h⟩), .inl (.inl (.inr h))]
  have h14 : (reg st.data .r14).toNat = c.start := by rw [h4.r14]; exact x.rsi
  have mk : ∀ {b}, st5.pc = Host.addrOf (k + b) → At5 k E m c b st st5 := fun h ↦
    ⟨a1, h, a2, by rw [a6, ← h14, BitVec.ofNat_toNat, BitVec.setWidth_eq], by rw [a5]; exact h14, a7, a8, a9, (a10 .rbp (by simp)).trans h4.rbp, a11.trans h4.df⟩
  rcases a12 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact .inr ⟨fun h ↦ b2 (hf.2 h), mk b1⟩
  · rw [ite_eq_left (by rw [h14]; exact x.cl.1)] at b2
    exact .inl ⟨hf.1 b1, mk b2⟩

/-- **The claim on a full slot**, after `__tls_get_addr`. -/
theorem full_go (x : Cx rt S S' tb E M V e c ks m) (hp : Placed code k) (hpL : Placed WitnessLayer.code kL) (hfull : SlotFull m.dmem E c.worker) {st : MachineState}
    (h4 : AtSlot k E m tb st) (hk : Kp S tb E M V c m st.data.dmem) : Go rt S tb E M V c m stop 0 [] st := by
  rw [Go, AllocGo]
  refine (ran_of (P := SlotEnd (skipSlots E M) (fun _ _ _ ↦ True) c m []) ((slot_seg x hp h4 hk).bindR fun st5 h5 ↦ ?_)).monoR fun _ h ↦ .inr h.symm
  have h5 := (h5.resolve_right fun h ↦ h.1 hfull).2
  obtain ⟨hF32, hF1, hF2, hF8, hfr, hS, hS0, htop⟩ := x.frm
  obtain ⟨d, hd1, hd2, hd3, hd4, hd5⟩ := exists_own x hk
  obtain ⟨hsv, hstop⟩ := h4.stack x hd1
  have hks : ks ≠ [] := fun h ↦ x.past.1 h hfull
  have hH := (x.past.2 hks).2
  have hHm : (skipSlots E M).H c.worker m.dmem = (slotPlace m.dmem E c.worker).blocks := skipSlots_full hfull
  have hl : ∀ q, InRange (slotAddr E c.worker) 32 q → d.get? q = m.dmem.get? q := fun q hq ↦ hd2 q (x.wOff (.inl hq))
  have hb : ∀ q, InWords (slotPlace m.dmem E c.worker).blocks q → d.get? q = m.dmem.get? q := fun q hq ↦ hd2 q (x.wOff (.inr (hHm ▸ hq)))
  have eb : (slotPlace d E c.worker).blocks = (slotPlace m.dmem E c.worker).blocks := (slotBlocks_eq hl fun q hq ↦ hb q ⟨_, mem_blocks_box _, boxHdr_in hq⟩).2
  let L : RtState := ⟨fun _ ↦ False, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
  have hrt : RtPre rt.loose S L { m with dmem := d } := ⟨hd4, ⟨fun _ h ↦ h, fun _ ↦ rfl⟩, ⟨fun _ h ↦ (nomatch h), .nil, fun _ h ↦ (nomatch h)⟩, fun _ _ h ↦ h,
    ⟨fun l hl ↦ ⟨hd5 l hl, (x.got.1 l hl).2, fun _ _ h ↦ h⟩, fun _ h ↦ (nomatch h), x.inn.gotApart⟩, fun l hl i hi hs ↦ x.got.2 _ hs l hl i hi (by simp [InRange])⟩
  have h0 : RtPre rt.loose (S - 56) L (belowPushes m d) := RtPre.belowPushes hrt (Frame.refl (W := fun _ ↦ False) hrt) (by omega)
  have hmem : ∀ {b}, b ∈ (slotPlace d E c.worker).blocks → b ∈ (skipSlots E M).H c.worker m.dmem := fun h ↦ by rw [hHm, ← eb]; exact h
  have hJm : ∀ p, SkipRs E M V c p → (d.get? p).isSome := fun p h ↦ by rw [hd2 p (x.rOff (.inl h))]; exact x.rMap (.inl h)
  have hrun := pool_body (C := CC rt S tb E M V c m []) (k := k) (kL := kL)
    (st := ⟨{ st5.data with dmem := d }, st5.pc⟩) (mst := M.after ks) hp hpL x.inn (memsetC_claim x.inn.budget) x.stack x.align x.cl (fun p hs h ↦ x.rOff (.inl h) hs) h0
    ((Frame.refl (W := fun _ ↦ False) h0).congr rfl) h5.pc h5.rsp h5.rdi h5.r12 h5.r13 h5.rbp h5.df hstop hsv (fun p hs ↦ ⟨fun h ↦ h, by show (d.get? p).isSome; rw [hd1 p hs]; exact hk.stk p hs⟩)
    (fun i hi ↦ by
      have hs : scratchRet m S (rspOf m + BitVec.ofNat 64 i) := by
        rw [scratchRet_iff hS0 htop, toNat_add_ofNat _ _ (by omega)]
        omega
      exact (hd1 _ hs).trans (hk.ret i hi))
    (fun p h ↦ (hd2 p (x.rOff (.inl (.inl h)))).trans (x.same p h)) (hH.congr hl hb) (fun i hi ↦ hJm _ (.inr (inRange_ofNat hi (by decide))))
    (fun b hbm p hp ↦ by
      have hw : CW E M m c p := .inr ⟨b, hmem hbm, hp⟩
      have hh := (x.held.each b (hmem hbm)).2.2
      refine ⟨fun h ↦ h, x.wOff hw, fun h ↦ hh.2.2.2 p hp (.inl (.inl h)), ?_, ?_⟩
      · rw [hHm] at hmem
        exact gotApart_of_mem (hH.got b (hmem hbm)) hp
      · show (d.get? p).isSome
        rw [hd2 p (x.wOff hw)]
        exact hh.1.isSome_of_inRange hp)
    (fun _ _ h ↦ h) (fun p h ↦ ⟨.inr (.inr (.inl h)), .inr (.inl h)⟩) (fun b hbm p hp ↦ ⟨.inr (.inl (.inr ⟨b, hmem hbm, hp⟩)), .inl (.inr ⟨b, hmem hbm, hp⟩)⟩)
    (fun p h ↦ .inl (.inl h)) fun p h ↦ .inr (.inr (.inr (.inl ⟨"memset", by decide, by decide, h⟩)))
  have hpair := eventually_pair hrun st5.data.dmem (Rd := AllocRd S (CR tb E M V c) (CW E M m c) m []) (Wr := AllocWr S (CW E M m c) m []) (d₂₀ := st5.data.dmem)
    (.init (fun _ h _ ↦ h) (fun _ h _ ↦ h) (fun q hq ↦ by rw [h5.mem]; exact hd3 q hq) fun q hq hs ↦ by
      have hq' : AllocRd S (CR tb E M V c) (CW E M m c) m [] q := hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr (.inr h)))
      rw [h5.mem, hd3 q hq']
      exact hs)
  refine hpair.monoR fun st' ⟨d1, hf, q1, q2, q3, q4, q5, q6⟩ ↦ ?_
  have q6 : (slotPlace d1 E c.worker).blocks = (slotPlace m.dmem E c.worker).blocks := q6.trans eb
  have l1 : ∀ q, InRange (slotAddr E c.worker) 32 q → st'.data.dmem.get? q = d1.get? q := fun q hq ↦ hf.rd q (.inr (.inl (.inl hq)))
  have l2 : ∀ q, InWords (slotPlace d1 E c.worker).blocks q → st'.data.dmem.get? q = d1.get? q := fun q hq ↦ hf.rd q (.inr (.inl (.inr (hHm ▸ q6 ▸ hq))))
  have q7 : (slotPlace st'.data.dmem E c.worker).blocks = (slotPlace m.dmem E c.worker).blocks :=
    (slotBlocks_eq l1 fun q hq ↦ l2 q ⟨_, mem_blocks_box _, boxHdr_in hq⟩).2.trans q6
  refine slotEnd_of x q1 q2 q3 q4 (q5.congr l1 l2) (fun ks' hI ↦ ?_) (fun b hb ↦ .inl (by rw [hHm, ← q7]; exact hb)) fun b hb ↦ by rw [q7, ← hHm]; exact hb
  have hks' : ks' ≠ [] := fun h ↦ hI.1 h hfull
  exact hH.same (hI.2 hks').2 (after_weights M ks) (after_weights M ks')

end

end

end ProverX64V3Clmul.KeccakGkr.Skip
