module

public import ProverAsm.Bus.X64.Table.Jobs.ExpVal
public import ProverAsm.Runtime.AllocWalk
public import ProverX64V3Clmul.KeccakGkr.StepSums.Claim
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: a claim's bytes, and its tasks to the return

`ExIn` is what a claim finds at its entry, `ex_ce` the claim as the code's own frame sees it. In a memory that has the claim's bytes, with the blocks `bs` in its hands, its code runs confined (`ce_ok`,
`ce_rd`, `ce_wr`) and sees the job (`ce_sees`). `ex_tail` is the run from the worker's slot to the claim's return.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table ProverAsm.Bus.X64.Table.Fold
open ProverAsm.Bus.X64.Table.Exp
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Bus

@[expose] public section

/-- **What claim `c` finds at its entry `m`**, with `S` bytes of stack, `S'` of them for what it calls. -/
structure ExIn [Host] (rt : Runtime) (S S' : Nat) (y : ExpandJob) (J : BitVec 64 → Prop) (e : DataMem) (tb : BitVec 64) (c : Claim) (m : MachineData) : Prop where
  job : y.In e
  places : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own
  claim : ClaimOf y.T (taskCount y.blocks taskBlocks) c
  rdi : reg m .rdi = y.data
  rsi : (reg m .rsi).toNat = c.start
  rdx : (reg m .rdx).toNat = c.stop
  stk : StackOk m S
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  room : 1968 + S' ≤ S
  s40 : 40 ≤ S'
  budget : rt.budget ≤ S'
  offJ : ∀ q, scratchRet m S q → ¬ J q
  got : GotSeen m S
  num : NumSeen S J tb c.worker m
  map : ∀ q, J q → (m.dmem.get? q).isSome
  reads : ∀ q, (InRegions y.objs q ∨ y.W c q) ∧ ¬ y.slotV c.worker q → m.dmem.get? q = e.get? q
  slot : ∃ ks, y.K.I c.worker ks m.dmem
  held : HeldOk S (RdNum True tb (InRegions y.objs)) (y.W c) m (y.K.H c.worker m.dmem)

/-- What the claim reads with the blocks `bs`, and what it writes. -/
abbrev exRd [Kraken.Labels] (S : Nat) (y : ExpandJob) (tb : BitVec 64) (c : Claim) (m : MachineData) (bs : List (BitVec 64 × Nat)) : BitVec 64 → Prop := AllocRd S (RdNum True tb (InRegions y.objs)) (y.K.Wr y.W m c) m bs
abbrev exWr (S : Nat) (y : ExpandJob) (c : Claim) (m : MachineData) (bs : List (BitVec 64 × Nat)) : BitVec 64 → Prop := AllocWr S (y.K.Wr y.W m c) m bs

/-- A step of the claim. -/
abbrev exTr [Host] (rt : Runtime) (S : Nat) (y : ExpandJob) (tb : BitVec 64) (c : Claim) (m : MachineData) (bs : List (BitVec 64 × Nat)) : MachineState → (MachineState → Prop) → Prop :=
  RunStepIn Host.exe rt.loose (exRd S y tb c m bs) (exWr S y c m bs)

/-- The claim as its code's frame sees it. -/
def exCe [Kraken.Labels] (S : Nat) (y : ExpandJob) (tb : BitVec 64) (c : Claim) (m : MachineData) : Ce where
  m := m
  S := S
  R q := InRegions y.objs q ∨ Num tb q ∨ HeapGot q
  W := y.K.Wr y.W m c

/-- **The claim's bytes in the memory `d`**, with the blocks `bs`: mapped, and, but for its stack, as at the entry. -/
structure ExNow [Kraken.Labels] (S : Nat) (y : ExpandJob) (tb : BitVec 64) (c : Claim) (m : MachineData) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  map : ∀ q, exRd S y tb c m bs q → (d.get? q).isSome
  same : ∀ q, (InRegions y.objs q ∨ Num tb q ∨ HeapGot q) ∨ y.K.Wr y.W m c q → d.get? q = m.dmem.get? q
  blocks : ∀ q, InWords bs q → ¬ exRd S y tb c m [] q

end

public section

variable [Host] {rt : Runtime} {S S' : Nat} {y : ExpandJob} {J : BitVec 64 → Prop} {e : DataMem} {tb : BitVec 64} {c : Claim} {m : MachineData} {bs : List (BitVec 64 × Nat)} {d : DataMem}

omit [Host] in
theorem Exp.of_toNat {r : BitVec 64} {n : Nat} (h : r.toNat = n) : r = BitVec.ofNat 64 n := by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ExIn.ownJ (E : ExIn rt S S' y J e tb c m) {q : BitVec 64} (h : y.W c q) : J q ∧ ¬ HeapGot q ∧ ¬ InRegions y.objs q :=
  h.elim (fun h ↦ E.places.slot _ E.claim.2.2 q h) fun h ↦ have := E.places.own c E.claim q h; ⟨this.1, this.2.1, this.2.2.1⟩

theorem ExIn.gotStk (E : ExIn rt S S' y J e tb c m) {q : BitVec 64} (hq : HeapGot q) : ¬ scratchRet m S q := fun hs ↦ by
  obtain ⟨l, hl, -, hr⟩ := hq
  have := E.got.2 q hs l hl (q - gotAddr l).toNat hr
  rw [BarFix.at_off] at this
  exact this (BarFix.self q)

/-- What the claim only reads. -/
theorem ExIn.rd (E : ExIn rt S S' y J e tb c m) {q : BitVec 64} (h : InRegions y.objs q ∨ Num tb q ∨ HeapGot q) : (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q ∧ ¬ y.K.Wr y.W m c q := by
  have hH : ∀ {q}, InWords (y.K.H c.worker m.dmem) q → ¬ AllocRd S (RdNum True tb (InRegions y.objs)) (y.W c) m [] q := fun ⟨b, hb, hq⟩ ↦ (E.held.each b hb).2.2.2.2.2 _ hq
  rcases h with h | h | h
  · have hj := E.places.read q h
    exact ⟨E.map q hj, fun hs ↦ E.offJ q hs hj, fun hw ↦ hw.elim (fun hw ↦ (E.ownJ hw).2.2 h) fun hw ↦ hH hw (.inl (.inl h))⟩
  · refine ⟨?_, E.num.stack q h, fun hw ↦ hw.elim (fun hw ↦ E.num.job q h (E.ownJ hw).1) fun hw ↦ hH hw (.inl (.inr ⟨trivial, h⟩))⟩
    exact BarFix.mapped E.num.word.1 h
  · refine ⟨?_, E.gotStk h, fun hw ↦ hw.elim (fun hw ↦ (E.ownJ hw).2.1 h) fun hw ↦ hH hw (.inr (.inr (.inr (.inl h))))⟩
    obtain ⟨l, hl, -, hr⟩ := h
    exact BarFix.mapped (E.got.1 l hl).1.1 hr

/-- What it writes. -/
theorem ExIn.wr (E : ExIn rt S S' y J e tb c m) {q : BitVec 64} (h : y.K.Wr y.W m c q) : (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q := by
  rcases h with h | ⟨b, hb, hq⟩
  · exact ⟨E.map q (E.ownJ h).1, fun hs ↦ E.offJ q hs (E.ownJ h).1⟩
  · have := E.held.each b hb
    exact ⟨BarFix.mapped this.2.2.1 hq, fun hs ↦ this.2.2.2.2.2 q hq (.inr (.inr (.inl hs)))⟩

theorem ExIn.stkMap (E : ExIn rt S S' y J e tb c m) {q : BitVec 64} (h : scratchRet m S q) : (m.dmem.get? q).isSome := BarFix.mapped E.stk.2.2 h

/-- At the entry, and after a run of the code's that wrote only the stack. -/
theorem ExIn.now (E : ExIn rt S S' y J e tb c m) (hk : Kept m.dmem d) (hs : SameOutside m.dmem d (scratchRet m S)) : ExNow S y tb c m [] d := by
  refine ⟨fun q hq ↦ hk q ?_, fun q hq ↦ hs q (hq.elim (fun h ↦ (E.rd h).2.1) fun h ↦ (E.wr h).2), fun q ⟨_, h, _⟩ ↦ by cases h⟩
  rcases hq with (h | ⟨-, h⟩) | h | h | h | ⟨_, h, -⟩
  exacts [(E.rd (.inl h)).1, (E.rd (.inr (.inl h))).1, (E.wr h).1, E.stkMap h, (E.rd (.inr (.inr h))).1, by cases h]

theorem exCe_ok (E : ExIn rt S S' y J e tb c m) (N : ExNow S y tb c m bs d) : (exCe S y tb c m).Ok (InWords bs) d := by
  have rd : ∀ {q}, InRegions y.objs q ∨ Num tb q ∨ HeapGot q → ∀ bs, exRd S y tb c m bs q := fun h bs ↦ by
    rcases h with h | h | h
    exacts [.inl (.inl h), .inl (.inr ⟨trivial, h⟩), .inr (.inr (.inr (.inl h)))]
  refine ⟨E.stk, E.al, by have := E.room; have := E.s40; show 2008 ≤ S; omega, E.df, fun q hq ↦ N.map q (.inr (.inr (.inl hq))), fun q hq ↦ ⟨N.map q (rd hq _), (E.rd hq).2.1, fun hw ↦ hw.elim (E.rd hq).2.2 fun hw ↦ N.blocks q hw (rd hq _)⟩, fun q hq ↦ ?_⟩
  rcases hq with hq | hq
  · exact ⟨N.map q (.inr (.inl hq)), (E.wr hq).2⟩
  · exact ⟨N.map q (.inr (.inr (.inr (.inr hq)))), fun hs ↦ N.blocks q hq (.inr (.inr (.inl hs)))⟩

/-- The code's frame stays within the claim's bytes. -/
theorem exCe_rd (K : (exCe S y tb c m).Ok (InWords bs) d) : ∀ q, ((exCe S y tb c m).v (InWords bs) d).Rd q → exRd S y tb c m bs q := fun q hq ↦ by
  rcases hq with (h | h | h) | (h | h) | h
  exacts [.inl (.inl h), .inl (.inr ⟨trivial, h⟩), .inr (.inr (.inr (.inl h))), .inr (.inl h), .inr (.inr (.inr (.inr h))), .inr (.inr (.inl (K.sub h).1))]

theorem exCe_wr (K : (exCe S y tb c m).Ok (InWords bs) d) : ∀ q, ((exCe S y tb c m).v (InWords bs) d).Wr q → exWr S y c m bs q := fun q hq ↦ by
  rcases hq with (h | h) | h
  exacts [.inl h, .inr (.inr h), .inr (.inl (K.sub h).1)]

/-- A step of the code in its aligned frame, and one in the entry's. -/
theorem exCe_lift (K : (exCe S y tb c m).Ok (InWords bs) d) : ∀ s P, step1Acc ((exCe S y tb c m).v (InWords bs) d).Rd ((exCe S y tb c m).v (InWords bs) d).Wr Host.exe s P → exTr rt S y tb c m bs s P := fun s P h ↦
  runStepIn_mono (exCe_rd K) (exCe_wr K) (ProverX64V3Clmul.KeccakGkr.StepSums.liftIn rt _ _ s P h)

theorem exCe_liftE (d : DataMem) : ∀ s P, step1Acc ((exCe S y tb c m).e d).Rd ((exCe S y tb c m).e d).Wr Host.exe s P → exTr rt S y tb c m bs s P := fun s P h ↦
  runStepIn_mono (fun q hq ↦ by
    rcases hq with (h | h | h) | h | h
    exacts [.inl (.inl h), .inl (.inr ⟨trivial, h⟩), .inr (.inr (.inr (.inl h))), .inr (.inl h), .inr (.inr (.inl h))]) (fun q hq ↦ hq.elim .inl fun h ↦ .inr (.inl h)) (ProverX64V3Clmul.KeccakGkr.StepSums.liftIn rt _ _ s P h)

theorem ev_mono {Rd Rd' Wr Wr' : BitVec 64 → Prop} {P : MachineState → Prop} {st : MachineState} (h1 : ∀ q, Rd q → Rd' q) (h2 : ∀ q, Wr q → Wr' q) (h : Eventually (RunStepIn Host.exe rt.loose Rd Wr) P st) :
    Eventually (RunStepIn Host.exe rt.loose Rd' Wr') P st := Eventually.of_imp (fun _ _ h ↦ runStepIn_mono h1 h2 h) h

/-- **The code sees the job.** -/
theorem ex_sees (E : ExIn rt S S' y J e tb c m) {x : Cx} (hR : x.R = (exCe S y tb c m).R) (hO : ∀ q, y.W c q → x.O q) (hS : 1928 ≤ x.S) (hs : ∀ q, InRegions y.objs q ∨ Num tb q ∨ HeapGot q → x.m0.dmem.get? q = m.dmem.get? q) : y.Sees e tb c x := by
  refine ⟨fun q hq ↦ by rw [hR]; exact hq, hO, fun q hq ↦ (hs q (.inl hq)).trans (E.reads q ⟨.inl hq, fun h ↦ (E.places.slot _ E.claim.2.2 q h).2.2 hq⟩), ?_, E.num.noWrap, fun l hl hn ↦ ?_, E.claim, hS⟩
  · exact E.num.word.of_agree fun i hi ↦ hs _ (.inr (.inl (inRange_ofNat hi (by decide))))
  · obtain ⟨g1, g2⟩ := E.got.1 l hl
    exact ⟨g1.of_agree fun i hi ↦ hs _ (.inr (.inr ⟨l, hl, hn, inRange_ofNat hi (by decide)⟩)), g2⟩

theorem exCe_sees (E : ExIn rt S S' y J e tb c m) (N : ExNow S y tb c m bs d) : y.Sees e tb c ((exCe S y tb c m).v (InWords bs) d) :=
  ex_sees E rfl (fun _ h ↦ .inl (.inl h)) (by have := E.room; have := E.s40; show 1928 ≤ S - 80; omega) fun q hq ↦ N.same q (.inl hq)

/-- A vector of one task is in no other. -/
theorem vec_mine (hi : y.In e) {t t' v v' : Nat} {q : BitVec 64} (h : v ∈ y.taskVecs t) (h' : v' ∈ y.taskVecs t') (hq : InRange (y.vec v) 192 q) (hq' : InRange (y.vec v') 192 q) : t = t' := by
  have b : v < 2 * y.side := pairVecs_lt h
  have b' : v' < 2 * y.side := pairVecs_lt h'
  have : v = v' := stride_mine hi.stateEnd b b' (Nat.le_refl _) hq hq'
  subst this
  exact pair_unique h h'

section
variable {k ke : Nat} {lw : Nat → Nat → F192} {rw : Nat → Nat → Nat → F192} {eF : Nat → F192} {p : BitVec 64} {st : MachineState} {u1 u2 u3 : Nat → F192Unreduced}

/-- **Between two tasks**, `t` the next one: the machine, the slot with the accumulators, and the vectors of the tasks done. -/
structure ExTurn (k : Nat) (y : ExpandJob) (tb : BitVec 64) (c : Claim) (m : MachineData) (S : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) (T : Tx) (p : BitVec 64) (t : Nat) (s : MachineState) : Prop where
  tk : TkSt ((exCe S y tb c m).v (InWords bs) d) k T c.stop t s
  top : (exCe S y tb c m).Top s.data
  reads : ∀ q, ((exCe S y tb c m).v (InWords bs) d).R q → s.data.dmem.get? q = d.get? q
  slot : y.ScratchVec c.worker s.data.dmem p
  acc : ∃ u1 u2 u3, ProdW s.data.dmem (off (y.slot c.worker) 32) u1 ∧ ProdW s.data.dmem (off (y.slot c.worker) 416) u2 ∧ ProdW s.data.dmem (off (y.slot c.worker) 800) u3 ∧ ∀ ks, y.K.I c.worker ks m.dmem → AccIs u1 u2 u3 (y.accT ks c.start t)
  vecs : ∀ t' < t, t' ∈ tasksOf c → ∀ v ∈ y.taskVecs t', X8At s.data.dmem (y.vec v) ((expandLarge y.s y.mcols y.eqr.toArray y.half).1 v)

omit [Host] in
/-- A word of an accumulator's slot before the accumulators. -/
theorem scr_agree {d d' : DataMem} {w : Nat} (h : y.ScratchVec w d p) (hd : ∀ i < 24, d'.get? (y.slot w + BitVec.ofNat 64 i) = d.get? (y.slot w + BitVec.ofNat 64 i)) : y.ScratchVec w d' p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.of_agree fun i hi ↦ hd i (by omega), h2.of_agree fun i hi ↦ ?_, h3.of_agree fun i hi ↦ ?_, h4⟩
  · show d'.get? (y.slot w + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) = d.get? (y.slot w + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hd _ (by omega)
  · show d'.get? (y.slot w + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) = d.get? (y.slot w + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hd _ (by omega)

omit [Host] in
/-- The block that a filled slot holds. -/
theorem held_of {d : DataMem} {w : Nat} (h : y.ScratchVec w d p) (hn : y.n < 2 ^ 52) : y.K.H w d = [(p, 2048 * y.n)] := by
  show (if wordOf d (y.slot w) 8 = 2 ^ 64 - 1 then [] else [(BitVec.ofNat 64 (wordOf d (off (y.slot w) 8) 8), 2048 * y.n)]) = _
  rw [h.1.2, h.2.1.2, ite_eq_right (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **One task more.** -/
theorem ex_turn (E : ExIn rt S S' y J e tb c m) (N : ExNow S y tb c m bs d) (hpl : NativeRustcX64.Placed Closure6Closure0Closure1.code k) (hpe : NativeRustcX64.Placed ExpandClosure2.code ke) (H : y.Els e lw rw eF)
    (oP : WObj ((exCe S y tb c m).v (InWords bs) d) p (2048 * y.n)) (aP : p.toNat % 32 = 0) (dP : ∀ q, InRange p (2048 * y.n) q → ¬ y.W c q) {t : Nat} (h1 : c.start ≤ t) (h2 : t < c.stop)
    (Q : ExTurn k y tb c m S bs d (y.tx lw rw eF p c.worker) p t st) {R : MachineState → Prop} (cont : ∀ st', ExTurn k y tb c m S bs d (y.tx lw rw eF p c.worker) p (t + 1) st' → Eventually (exTr rt S y tb c m bs) R st') :
    Eventually (exTr rt S y tb c m bs) R st := by
  have K := exCe_ok E N
  have V := exCe_sees E N
  have hi := E.job
  have hp := E.places
  have hg := K.good
  have hc := E.claim
  have hb := hi.large
  have hs := hi.stateEnd
  unfold NoWrap at hs
  have q0 : y.blocks ≤ y.side := Nat.le_mul_of_pos_right _ hi.width
  have hst : c.stop ≤ (y.blocks + 16 - 1) / 16 := hc.2.1
  have mt : t ∈ tasksOf c := mem_tasksOf.2 (by omega)
  have ht : 16 * t < y.blocks := by omega
  have B := ex_bc hi V hp H oP aP dP mt ht
  obtain ⟨oS, aS⟩ := ex_slot hi V
  obtain ⟨u1, u2, u3, p1, p2, p3, hacc⟩ := Q.acc
  have tks : ∀ {z : Nat}, z ∈ tasksOf ⟨t, t + 1, 0⟩ → z = t := fun hz ↦ by have := mem_tasksOf.1 hz; dsimp only at this; omega
  have me : t ∈ tasksOf ⟨t, t + 1, 0⟩ := mem_tasksOf.2 (by dsimp only; omega)
  -- what the task writes
  let T := y.tx lw rw eF p c.worker
  let x := (exCe S y tb c m).v (InWords bs) d
  have wrt : ∀ a, T.Wr x t a → (∃ v ∈ y.taskVecs t, InRange (y.vec v) 192 a) ∨ InRange (off (y.slot c.worker) 32) 1152 a ∨ Low x a ∨ InRange p (2048 * y.n) a := fun a ha ↦ by
    have part : ∀ j < 2, InRange (off (y.xd.b j) (192 * (16 * t * y.s.width))) (192 * (y.s.width * y.xd.nb t)) a → ∃ v ∈ y.taskVecs t, InRange (y.vec v) 192 a := fun j hj ha ↦ by
      rw [ex_at] at ha
      obtain ⟨z, hz, v, hv, hq⟩ := ex_own_in (c := ⟨t, t + 1, 0⟩) hj me ha
      exact ⟨v, tks hz ▸ hv, hq⟩
    rcases ha with (ha | ha | ha | ha) | ha
    exacts [.inl (part 0 (by decide) ha), .inl (part 1 (by decide) ha), .inr (.inl ha), .inr (.inr (.inl ha)), .inr (.inr (.inr ha))]
  have vO : ∀ {a v z}, z ∈ tasksOf c → v ∈ y.taskVecs z → InRange (y.vec v) 192 a → y.own c a := fun hz hv hq ↦ ⟨_, hz, _, hv, hq⟩
  have hWr : ∀ a, T.Wr x t a → x.O a ∨ Low x a := fun a ha ↦ by
    rcases wrt a ha with ⟨v, hv, ha⟩ | ha | ha | ha
    exacts [.inl (V.own _ (.inr (vO mt hv ha))), .inl (V.own _ (.inl (in_sub oS.1 (by decide) (by decide) ha))), .inr ha, .inl (obj_in oP ha)]
  have lk : ∀ q' ∈ tkL, q'.2 ≤ x.fsz + 8 := by show ∀ q' ∈ tkL, q'.2 ≤ 1920; decide
  refine Exp.task_turn (T := T) (colP := y.colP) (exCe_lift K) hpl hpe (ex_xd hi V hp) (ex_col hi V hp) (tx_ok y lw rw eF p c.worker) ht h2 (by omega) B Q.reads Q.tk p1 p2 p3 fun s' D T' dn p1' p2' p3' ↦ cont s' ?_
  refine ⟨T', Q.top.did K D (by simp [Exp.blkCh]) (by decide) hWr, fun q hq ↦ (readL D hg lk hWr hq).trans (Q.reads q hq), scr_agree Q.slot fun i hi' ↦ ?_, ⟨_, _, _, p1', p2', p3', fun ks hk ↦ ?_⟩, fun t' h3 ht' v hv ↦ ?_⟩
  · have hV : y.slotV c.worker (y.slot c.worker + BitVec.ofNat 64 i) := inRange_ofNat (by omega) (by decide)
    refine D.own hg lk (oS.2.2 i (by omega)) fun hw ↦ ?_
    rcases wrt _ hw with ⟨v, hv, ha⟩ | ha | ha | ha
    · exact (hp.own c hc _ (vO mt hv ha)).2.2.2 _ hc.2.2 hV
    · have n1 := oS.1
      unfold NoWrap at n1
      have e1 : (off (y.slot c.worker) 32).toNat = (y.slot c.worker).toNat + 32 := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
      have e2 : (y.slot c.worker + BitVec.ofNat 64 i).toNat = (y.slot c.worker).toNat + i := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
      have := (Sym.inRange_iff (by omega)).1 ha
      omega
    · exact low_own hg (oS.2.2 i (by omega)) ha
    · exact dP _ ha (.inl hV)
  · rw [y.accT_succ ks h1]
    exact exp_acc hi H ht (hacc ks hk)
  · by_cases he : t' = t
    · subst he
      exact exp_vecs hi H dn v hv
    · refine x8At_agree (Q.vecs t' (by omega) ht' v hv) fun q hq ↦ D.own hg lk (V.own _ (.inr (vO ht' hv hq))) fun hw ↦ ?_
      have ho := hp.own c hc _ (vO ht' hv hq)
      rcases wrt _ hw with ⟨v', hv', ha⟩ | ha | ha | ha
      · exact he (vec_mine hi hv hv' hq ha)
      · exact ho.2.2.2 _ hc.2.2 (in_sub oS.1 (by decide) (by decide) ha)
      · exact low_own hg (V.own _ (.inr (vO ht' hv hq))) ha
      · exact dP _ ha (.inr (vO ht' hv hq))

/-- **From the worker's filled slot to the claim's return.** -/
theorem ex_tail (E : ExIn rt S S' y J e tb c m) (N : ExNow S y tb c m bs d) (hpl : NativeRustcX64.Placed Closure6Closure0Closure1.code k) (hpe : NativeRustcX64.Placed ExpandClosure2.code ke)
    (oP : WObj ((exCe S y tb c m).v (InWords bs) d) p (2048 * y.n)) (dP : ∀ q, InRange p (2048 * y.n) q → ¬ y.W c q) (hH : y.K.H c.worker m.dmem = [(p, 2048 * y.n)] ∧ bs = [] ∨ y.K.H c.worker m.dmem = [] ∧ bs = [(p, 2048 * y.n)])
    (A : AtX ((exCe S y tb c m).v (InWords bs) d) k 36 st) (df : st.data.df = false) (top : (exCe S y tb c m).Top st.data) (hR : ∀ q, ((exCe S y tb c m).v (InWords bs) d).R q → st.data.dmem.get? q = d.get? q)
    (h12 : reg st.data .r12 = reg m .rdx) (h13 : reg st.data .r13 = y.mrc) (h15 : reg st.data .r15 = reg m .rsi) (f40 : FV ((exCe S y tb c m).v (InWords bs) d) st.data 40 (y.slot c.worker)) (hs : y.ScratchVec c.worker st.data.dmem p)
    (p1 : ProdW st.data.dmem (off (y.slot c.worker) 32) u1) (p2 : ProdW st.data.dmem (off (y.slot c.worker) 416) u2) (p3 : ProdW st.data.dmem (off (y.slot c.worker) 800) u3) (hv : ∀ ks, y.K.I c.worker ks m.dmem → AccIs u1 u2 u3 (y.acc ks)) :
    Eventually (exTr rt S y tb c m bs) (SlotEnd y.K y.Q c m bs) st := by
  have K := exCe_ok E N
  have V := exCe_sees E N
  have hi := E.job
  have hg := K.good
  have hc := E.claim
  have hlt := hc.1
  have hb := hi.large
  have hse := hi.stateEnd
  unfold NoWrap at hse
  have q0 : y.blocks ≤ y.side := Nat.le_mul_of_pos_right _ hi.width
  have hst : c.stop ≤ (y.blocks + 16 - 1) / 16 := hc.2.1
  obtain ⟨oS, aS⟩ := ex_slot hi V
  obtain ⟨lw, rw, eF, H⟩ := hi.els
  have lp : ∀ q' ∈ [(176, 192), (712, 744)], q'.2 ≤ ((exCe S y tb c m).v (InWords bs) d).fsz + 8 := by show ∀ q' ∈ [(176, 192), (712, 744)], q'.2 ≤ 1920; decide
  have w8 : WAt st.data.dmem (y.slot c.worker) 8 p := by have := wAt_of_wordAt hs.2.1; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have w16 : WAt st.data.dmem (y.slot c.worker) 16 (BitVec.ofNat 64 (32 * y.n)) := wAt_of_wordAt hs.2.2.1
  refine load_step (T := y.tx lw rw eF p c.worker) (exCe_lift K) hpl oS A df hlt (h12.trans (Exp.of_toNat E.rdx)) h13 (h15.trans (Exp.of_toNat E.rsi)) f40 w8 w16 fun s1 D1 T1 ↦ ?_
  have own1 : ∀ q, ((exCe S y tb c m).v (InWords bs) d).O q → s1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ D1.own hg lp hq fun h ↦ h
  have sO : ∀ i < 1184, ((exCe S y tb c m).v (InWords bs) d).O (y.slot c.worker + BitVec.ofNat 64 i) := oS.2.2
  have pO : ∀ {o : Nat} {u : Nat → F192Unreduced}, o + 384 ≤ 1184 → ProdW st.data.dmem (off (y.slot c.worker) o) u → ProdW s1.data.dmem (off (y.slot c.worker) o) u := fun ho h ↦ Did.prodW D1 hg lp (oS.part (by decide) ho) (fun _ _ h ↦ h) h
  -- the tasks
  have loop : ∀ (n t : Nat) (s : MachineState), t + n = c.stop → c.start ≤ t → ExTurn k y tb c m S bs d (y.tx lw rw eF p c.worker) p t s →
      (∀ s', ExTurn k y tb c m S bs d (y.tx lw rw eF p c.worker) p c.stop s' → Eventually (exTr rt S y tb c m bs) (SlotEnd y.K y.Q c m bs) s') →
      Eventually (exTr rt S y tb c m bs) (SlotEnd y.K y.Q c m bs) s := by
    intro n
    induction n with
    | zero => intro t s hn _ Q ct; obtain rfl : t = c.stop := by omega
              exact ct s Q
    | succ n ih => intro t s hn h1 Q ct
                   exact ex_turn E N hpl hpe H oP hs.2.2.2 dP h1 (by omega) Q fun s' Q' ↦ ih (t + 1) s' (by omega) (by omega) Q' ct
  refine loop (c.stop - c.start) c.start s1 (by omega) (Nat.le_refl _) ⟨T1, top.did K D1 (by simp) (by decide) (fun _ h ↦ h.elim), fun q hq ↦ (D1.read hg lp (fun _ h ↦ h.elim) hq).trans (hR q hq), scr_agree hs fun i hi ↦ own1 _ (sO i (by omega)),
    ⟨u1, u2, u3, pO (by decide) p1, pO (by decide) p2, pO (by decide) p3, fun ks hk ↦ by rw [y.accT_start]; exact hv ks hk⟩, fun t' h3 ht' ↦ absurd (mem_tasksOf.1 ht').1 (by omega)⟩ fun s2 Q ↦ ?_
  have A2 := Q.tk.at'
  rw [ite_eq_left rfl] at A2
  refine epilogue K (exCe_liftE d) hpl A2.pc A2.kept Q.top fun s3 e1 e2 e3 e4 e5 ↦ .done _ ⟨e1, e2, e3, e4.trans Q.tk.df, ⟨fun t ht v hv ↦ ?_, fun b hb ↦ ?_, fun ks hk ↦ ?_⟩, fun b hb ↦ ?_⟩
  · exact x8At_agree (Q.vecs t (by have := mem_tasksOf.1 ht; omega) ht v hv) fun q _ ↦ e5 q
  all_goals have sv := scr_agree Q.slot fun i _ ↦ e5 _
  · rw [held_of sv hi.colsFew] at hb
    rcases hH with ⟨h, -⟩ | ⟨-, h⟩
    exacts [.inl (h ▸ hb), .inr (h ▸ hb)]
  · obtain ⟨u1, u2, u3, p1, p2, p3, hv⟩ := Q.acc
    exact exp_end sv (ProdW.agree p1 fun i _ ↦ e5 _) (ProdW.agree p2 fun i _ ↦ e5 _) (ProdW.agree p3 fun i _ ↦ e5 _) (hv ks hk)
  · rw [held_of sv hi.colsFew]
    rcases hH with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hb
    exacts [hb, by cases hb]

end

end

end ProverAsm.Bus.X64.Table
