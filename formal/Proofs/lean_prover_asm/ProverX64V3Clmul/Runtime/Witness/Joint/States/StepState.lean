import ProverX64V3Clmul.Runtime.Witness.Joint.States.LowStack
import ProverAsm.Contract.Bus.Rows.Kit
import ProverAsm.Heavy

/-!
# From a cut's state to a later one

`BodyState.lean` has the process at one cut. Here are two cuts of one process:

- `Parts.grow`: more blocks and more bytes, in the new blocks or in free words of the frame;
- `step_exists`: from the process at a cut, the allocations `ns'` give the process at a later cut. The blocks of the first are still there;
- `step_same`: between the two, memory changes only where the lists of bytes differ and in the runtime's memory;
- `step_back`: **the later state is a callee's return to the first** (`Rows.Back`), for a callee that may write the regions `Wr` and take the blocks `freed`.
-/

namespace ProverAsm.Witness.StepState

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Rows
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BodyState
open ProverAsm.Witness.Commit (Ent w LayOk)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.ColdFill
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted granted blocksAt nexts le_nexts)
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## More blocks -/

/-- **More blocks and more bytes.** -/
theorem _root_.ProverAsm.Witness.BodyState.Parts.grow {W : Witness} {sizes ns' : List Nat} {own new : List (BitVec 64 × Nat)} {es xs : List Ent} (P : Parts W sizes own es) {N : Nat} (hN : nexts 0x10100750 sizes = N) (hb : blocksAt N ns' = new)
    (hr : nexts N ns' ≤ 0x1c000000) (hp : ∀ n ∈ ns', 0 < n) (hnl : LayOk new ∧ ∀ r ∈ new, 0 < r.2) (hl : ∀ e ∈ xs, e.2.2.length = e.2.1) (hx : LayOk (xs.map fun e ↦ (e.1, e.2.1)))
    (hq : ∀ e ∈ xs, ((0x3FE480 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x3FF008) ∧ ∀ e' ∈ es, (e'.1, e'.2.1) ∈ own ∨ Apart e'.1 e'.2.1 e.1 e.2.1) ∨ (e.1, e.2.1) ∈ new) : Parts W (sizes ++ ns') (own ++ new) (es ++ xs) := by
  have hN0 : N ≤ nexts N ns' := le_nexts ns' N
  have hN1 : 0x10100750 ≤ N := hN ▸ le_nexts sizes _
  have B : ∀ b ∈ own, b.1.toNat + b.2 ≤ N := fun b h ↦ hN ▸ (blocksAt_at sizes 0x10100750 (by omega) b ((P.blocks b).2 h)).2
  have C : ∀ b ∈ new, N + 16 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x1c000000 := fun b h ↦ by
    have := blocksAt_at ns' N (by omega) b (hb ▸ h)
    omega
  have e1 : blocksAt 0x10100750 (sizes ++ ns') = blocksAt 0x10100750 sizes ++ new := by rw [(blocksAt_append _ _ _).1, hN, hb]
  have prog : ∀ e ∈ progE W, 0x100000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x102000 := fun e he ↦ by
    have : (e.1, e.2.1) ∈ [(0x100088#64, 16), (0x101000#64, 256)] := List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
    exact (show ∀ r ∈ [(0x100088#64, 16), (0x101000#64, 256)], 0x100000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x102000 by decide) _ this
  have cross : ∀ e' ∈ progE W ++ es, ∀ e ∈ xs, Apart e'.1 e'.2.1 e.1 e.2.1 := fun e' he' e he ↦ by
    have place : ((0x100000 ≤ e'.1.toNat ∧ e'.1.toNat + e'.2.1 ≤ 0x102000) ∨ (e' ∈ es ∧ 0x3FE480 ≤ e'.1.toNat ∧ e'.1.toNat + e'.2.1 ≤ 0x3FF008)) ∨ (e'.1, e'.2.1) ∈ own :=
      (List.mem_append.1 he').elim (fun h ↦ .inl (.inl (prog e' h))) fun h ↦ (P.rest e' h).imp_left fun h' ↦ .inr ⟨h, h'⟩
    have inOwn : (e'.1, e'.2.1) ∈ own → Apart e'.1 e'.2.1 e.1 e.2.1 := fun h ↦ by
      have h1 := B _ h
      have h2 := (P.at' _ h).1
      dsimp only at h1 h2
      rcases hq e he with ⟨h3, -⟩ | h3
      · exact .inr (by omega)
      · have := (C _ h3).1
        dsimp only at this
        exact .inl (by omega)
    rcases place with (h | ⟨h, h'⟩) | h
    · rcases hq e he with ⟨h3, -⟩ | h3
      · exact .inl (by omega)
      · have := (C _ h3).1
        dsimp only at this
        exact .inl (by omega)
    · rcases hq e he with ⟨-, h3⟩ | h3
      · exact (h3 e' h).elim inOwn id
      · have := (C _ h3).1
        dsimp only at this
        exact .inl (by omega)
    · exact inOwn h
  exact {
    honest := P.honest
    args :=
      { pos := fun n hn ↦ (List.mem_append.1 hn).elim (P.args.pos n) (hp n)
        room := by rw [(blocksAt_append _ _ _).2, hN]; exact Nat.le_trans hr (by decide)
        len := fun e he ↦ by
          rw [← List.append_assoc] at he
          exact (List.mem_append.1 he).elim (P.args.len e) (hl e)
        lay := by
          rw [← List.append_assoc, List.map_append]
          refine ⟨fun r hr ↦ (List.mem_append.1 hr).elim (P.args.lay.1 r) (hx.1 r), List.pairwise_append.2 ⟨P.args.lay.2, hx.2, fun a ha b hb ↦ ?_⟩⟩
          obtain ⟨e', he', rfl⟩ := List.mem_map.1 ha
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
          exact cross e' he' e he
        place := fun e he ↦ by
          rw [← List.append_assoc] at he
          rw [e1]
          rcases List.mem_append.1 he with he | he
          · exact (P.args.place e he).imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_append_left _ hb, h⟩
          · rcases hq e he with ⟨h, -⟩ | h
            · exact .inl (by omega)
            · exact .inr ⟨_, List.mem_append_right _ h, rfl, Nat.le_refl _⟩ }
    blocks := fun b ↦ by rw [e1, List.mem_append, List.mem_append]; exact or_congr_left (P.blocks b)
    lay := ⟨fun r hr ↦ (List.mem_append.1 hr).elim (P.lay.1 r) (hnl.1.1 r), List.pairwise_append.2 ⟨P.lay.2, hnl.1.2, fun a ha b hb ↦ .inl (by have := B a ha; have := (C b hb).1; omega)⟩⟩
    at' := fun r hr ↦ (List.mem_append.1 hr).elim (P.at' r) fun h ↦ by have := C r h; omega
    pos := fun r hr ↦ (List.mem_append.1 hr).elim (P.pos r) (hnl.2 r)
    rest := fun e he ↦ by
      rcases List.mem_append.1 he with he | he
      · exact (P.rest e he).imp_right (List.mem_append_left _)
      · exact (hq e he).imp (·.1) (List.mem_append_right _)
    saved := fun o ho ↦ List.mem_append_left _ (P.saved o ho) }

/-! ## The later state -/

section
variable [Host] [End] {G C : Label → Nat} {σ1 σ2 : RtState} {d1 d2 : DataMem} {W : Witness} {ns1 ns' : List Nat} {own1 own2 : List (BitVec 64 × Nat)} {es1 es2 : List Ent}

omit [End] in
/-- The blocks of two rounds of allocations. -/
theorem granted_trans {r r1 r2 : RtState} {d d1 d2 : DataMem} {h1 h2 : Nat} {b1 b2 : List (BitVec 64 × Nat)} (A : Granted r r1 d d1 h1 b1) (B : Granted r1 r2 d1 d2 h2 b2) : Granted r r2 d d2 h2 (b1 ++ b2) where
  inv := B.inv
  apart := B.apart
  got := B.got
  live b := by rw [B.live, A.live, List.mem_append]; tauto
  own p h := A.own p (B.own p h)
  from' b hb := (List.mem_append.1 hb).elim (A.from' b) fun h i hi ↦ A.own _ (B.from' b h i hi)
  same p hp := (B.same p fun h ↦ hp (A.own p h)).trans (A.same p hp)
  kept p hp := B.kept p (A.kept p hp)
  unm p hp := (B.unm p (by rw [A.unm p hp]; exact hp)).trans (A.unm p hp)
  threads := ⟨B.threads.1.trans A.threads.1, B.threads.2.trans A.threads.2⟩

/-- The allocations from the first cut to the second. -/
abbrev More (σ1 σ2 : RtState) (d1 d2 : DataMem) (ns1 ns' : List Nat) : Prop := Granted σ1 σ2 d1 d2 (nexts (nexts 0x10100750 ns1) ns') (blocksAt (nexts 0x10100750 ns1) ns')

/-- **The process at a later cut**, with the blocks `ns'` more. -/
theorem step_exists (P : Proc G C σ1 d1 W ns1 own1 es1) (T : Parts W (ns1 ++ ns') own2 es2) : ∃ σ2 d2, More σ1 σ2 d1 d2 ns1 ns' ∧ Proc G C σ2 d2 W (ns1 ++ ns') own2 es2 := by
  have hr := T.args.room
  rw [(blocksAt_append _ _ _).2] at hr
  obtain ⟨σ2, d2, h⟩ := granted ns' σ1 d1 (nexts 0x10100750 ns1) P.heap.inv P.heap.apart P.heap.got (fun n hn ↦ T.args.pos n (List.mem_append_right _ hn)) hr
  refine ⟨σ2, d2, h, P.hF, P.hT, T, ?_⟩
  have := granted_trans P.heap h
  rwa [← (blocksAt_append _ _ _).1, ← (blocksAt_append _ _ _).2] at this

variable (P1 : Proc G C σ1 d1 W ns1 own1 es1) (P2 : Proc G C σ2 d2 W (ns1 ++ ns') own2 es2) (M : More σ1 σ2 d1 d2 ns1 ns')
include P1 P2 M

/-- **What may have changed**: where the bytes differ, and the runtime's memory. -/
theorem step_same {X : BitVec 64 → Prop} (h1 : ∀ e ∈ es1, e ∈ es2 ∨ ∀ q, InRange e.1 e.2.1 q → X q) (h2 : ∀ e ∈ es2, e ∈ es1 ∨ ∀ q, InRange e.1 e.2.1 q → X q) {p : BitVec 64} (hp : ¬ X p) (ho : ¬ σ1.own p) :
    (dmB d2 W es2).get? p = (dmB d1 W es1).get? p := by
  have both : ∀ e ∈ progE W ++ es1, e ∈ progE W ++ es2 → InRange e.1 e.2.1 p → (dmB d2 W es2).get? p = (dmB d1 W es1).get? p := fun e a1 a2 hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    have hi' : i < e.2.2.length := by rw [P1.parts.args.len e a1]; exact hi
    exact (P2.now.holds a2 i hi').trans (P1.now.holds a1 i hi').symm
  by_cases c1 : ∃ e ∈ progE W ++ es1, InRange e.1 e.2.1 p
  · obtain ⟨e, he, hq⟩ := c1
    refine both e he ?_ hq
    exact (List.mem_append.1 he).elim (List.mem_append_left _) fun h ↦ (h1 e h).elim (List.mem_append_right _) fun h ↦ absurd (h p hq) hp
  by_cases c2 : ∃ e ∈ progE W ++ es2, InRange e.1 e.2.1 p
  · obtain ⟨e, he, hq⟩ := c2
    refine both e ?_ he hq
    exact (List.mem_append.1 he).elim (List.mem_append_left _) fun h ↦ (h2 e h).elim (List.mem_append_right _) fun h ↦ absurd (h p hq) hp
  · unfold dmB
    rw [mem_out P2.parts.args fun e he hq ↦ c2 ⟨e, he, hq⟩, mem_out P1.parts.args fun e he hq ↦ c1 ⟨e, he, hq⟩]
    exact M.same p ho

/-- **The later state is a return to the first cut's call.** -/
theorem step_back {R1 R2 : Reg64s} {S : Nat} {freed Wr own' : List (BitVec 64 × Nat)} (h1 : ∀ e ∈ es1, e ∈ es2 ∨ ∀ q, InRange e.1 e.2.1 q → InRegions Wr q ∨ σ1.own q) (h2 : ∀ e ∈ es2, e ∈ es1 ∨ ∀ q, InRange e.1 e.2.1 q → InRegions Wr q ∨ σ1.own q)
    (hsp : R2.rsp.toBitVec = R1.rsp.toBitVec + 8#64) (hs : ∀ r, calleeSaved r = true → reg (mB R2 (dmB d2 W es2)) r = reg (mB R1 (dmB d1 W es1)) r)
    (ho : ∀ b ∈ own', b ∈ own2) (hf : ∀ b ∈ own', b ∈ own1 → b ∈ freed) (ha : own'.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hst : ∀ b ∈ own', OffStack (mB R1 (dmB d1 W es1)) S b.1 b.2) :
    Back ProverAsm.Witness.States.holeLib S (held σ1) 2 pE wE tbP cellW (scW C) freed Wr (mB R1 (dmB d1 W es1)) (held σ2) own' ⟨mB R2 (dmB d2 W es2), retOf (mB R1 (dmB d1 W es1))⟩ where
  pc := rfl
  rsp := hsp
  df := rfl
  saved := hs
  run := ⟨(scW C).lines, ⟨have h := P2.now.rt; ⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩, fun b hb _ _ ↦ (M.live b).2 (.inr hb), P2.now.ready,
      fun q hq ↦ .inl ((ProverX64V3Clmul.Runtime.poolMem_congr_of (fun _ p hp ↦ (P1.now.arr p hp).trans (P1.entry.arr p hp).symm) q).2 (P2.pool hq)), fun i _ p hp ↦ absurd hp lines_none,
      fun b hb hn p hp ↦ by
        have hb : b ∈ blocksAt (nexts 0x10100750 ns1) ns' := ((M.live b).1 hb).resolve_right hn
        obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
        exact .inl (.inl (.inl (M.from' b hb i hi))),
      fun p hp ↦ .inl (hp.imp_left (M.own p)), M.threads⟩,
    fun b hb hx ↦ by
      obtain ⟨i, -, e⟩ := List.mem_map.1 hx
      exact lines_none (C := C) (i := i) (p := b.1) (by rw [e]; exact inRange_self (P2.parts.pos _ (ho b hb)))⟩
  inTask := by rw [WarmProve.tb_eq]; exact P2.now.inTask
  hole p hp _ := P2.now.hole p hp
  mem p hp := step_same P1 P2 M h1 h2 (fun h ↦ hp (h.elim (fun h ↦ .inr (.inr h)) fun h ↦ .inl (.inr (.inl (.inl h))))) fun h ↦ hp (.inl (.inr (.inl (.inl h))))
  kept p _ h := by
    rcases Nat.lt_or_ge p.toNat 0x40001000 with h1 | h1
    · exact P2.some h1
    · have n : ¬ σL.own p := WarmState.free_own (.inr (.inl (by omega)))
      have e : (dmB d2 W es2).get? p = (dmB d1 W es1).get? p := (P2.same (.inr (by omega)) n).trans (P1.same (.inr (by omega)) n).symm
      exact (congrArg Option.isSome e).trans h
  old b hb hl := by
    refine (P1.live.1 hl).elim (fun h ↦ .inl (hf b hb h)) fun hl ↦ ?_
    have h0 := P2.parts.pos _ (ho b hb)
    have h1 := (P2.blk ⟨b, ho b hb, inRange_self h0⟩).1.1
    exact absurd (by rwa [show b.1 + BitVec.ofNat 64 0 = b.1 from BitVec.add_zero _]) ((rtT (B := 0) P1.hF).2.1.1 b hl 0 h0)
  own := ⟨fun b hb ↦ P2.live.2 (.inl (ho b hb)), ha, hst⟩

end

end ProverAsm.Witness.StepState
