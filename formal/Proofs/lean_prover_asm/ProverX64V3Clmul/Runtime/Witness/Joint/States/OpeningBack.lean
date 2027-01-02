import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpeningCut
import ProverAsm.Heavy

/-!
# `pcs::open` has returned to `prove_execution`, with two threads

**`back_exists`**: from the state at the call (`Now`), for each transcript that the opening can leave (a sponge, a proof of 2 ^ 20 bytes at most, three openings at most of `0x29000` bytes at most) and each value of AL, there is a later state
where the callee has returned (`Rows.Back`) with this transcript in the `ProverState`, and with a ready pool of two threads.

Between the two: the library handed out four blocks, for the openings' array and for three openings; the proof is in its block as before. The blocks that the callee may free are still there: no clause forbids it.

**What it does not show**: that a run of `pcs::open` goes from the first state to the second.
-/

namespace ProverAsm.Witness.OpeningCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Stages
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.BusEntry (hdr length_hdr length_w holdsAt_append)
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of noWrap_of)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Witness.StepState ProverAsm.Witness.TablesCut ProverAsm.Witness.RebuildCut ProverAsm.Witness.ReductionCut
open ProverAsm.Statement.Whir (ringBlock PsBufs VecBytesAt)
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## The new blocks -/

/-- The openings' array, and opening `i`. -/
def aOs : BitVec 64 := 0x11951100#64
def oP (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x11951170 + 0x29010 * i)
def sizesB : List Nat := [96, 0x29000, 0x29000, 0x29000]
def newQ : List (BitVec 64 × Nat) := [(aOs, 96), (oP 0, 0x29000), (oP 1, 0x29000), (oP 2, 0x29000)]

theorem newQ_eq : nexts 0x119510b0 sizesR = 0x119510f0 ∧ blocksAt 0x119510f0 sizesB = newQ ∧ nexts 0x119510f0 sizesB ≤ 0x1c000000 ∧ (∀ n ∈ sizesB, 0 < n) ∧ LayOk newQ ∧ ∀ r ∈ newQ, 0 < r.2 := by decide +kernel

theorem next_p : nexts 0x10100750 sizesP = 0x119510f0 := by rw [(blocksAt_append _ _ _).2, next_v]; exact newQ_eq.1

/-- The buffers of a transcript with `n` openings. -/
def bufsQ (n : Nat) : PsBufs := ⟨(aPf, 0x100000), (aOs, 4), (List.range n).map fun i ↦ (oP i, 0x29000)⟩

theorem bufsQ_lay : ∀ n < 4, LayOk (bufsQ n).blocks := by decide +kernel
theorem bufsQ_in : ∀ n < 4, ∀ b ∈ (bufsQ n).blocks, b = (aPf, 0x100000) ∨ b ∈ newQ := by decide +kernel
theorem newQ_at : ∀ b ∈ (aPf, 0x100000) :: newQ, 0x400000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x40000000 ∧ 0 < b.2 := by decide +kernel
theorem newQ_ge : ∀ b ∈ newQ, 0x119510f0 ≤ b.1.toNat := by decide +kernel

theorem bufsQ_ok (n : Nat) (hn : n < 4) : LayOk (bufsQ n).blocks ∧ ∀ b ∈ (bufsQ n).blocks, (b = (aPf, 0x100000) ∨ (b ∈ newQ ∧ 0x119510f0 ≤ b.1.toNat)) ∧ 0x400000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x40000000 ∧ 0 < b.2 :=
  ⟨bufsQ_lay n hn, fun b hb ↦ ⟨(bufsQ_in n hn b hb).imp_right fun h ↦ ⟨h, newQ_ge b h⟩, newQ_at b ((bufsQ_in n hn b hb).elim (fun h ↦ h ▸ List.mem_cons_self) (List.mem_cons_of_mem _))⟩⟩

theorem ownP_lt : ∀ b ∈ newV ++ newR ++ newX ++ newO, b.1.toNat < 0x119510f0 := by decide +kernel

/-! ## The bytes -/

/-- An entry of the lists lies in the `ProverState`. -/
def InPs (e : Ent) : Prop := (fA 960).toNat ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ (fA 960).toNat + 288

instance (e : Ent) : Decidable (InPs e) := by unfold InPs; infer_instance

/-- **The `ProverState`** at the return, with the sponge's bytes `B`, and the openings. -/
def newT (B pf : List UInt8) (ops : List (List UInt8)) : List Ent :=
  [(fA 960, 240, B), (fA 1200, 8, w 0x100000), (fA 1208, 8, w aPf.toNat), (fA 1216, 8, w pf.length), (fA 1224, 8, w 4), (fA 1232, 8, w aOs.toNat), (fA 1240, 8, w ops.length),
    (aOs, 96, pad 96 (chunks ops.length fun i ↦ hdr 0x29000 (oP i) (ops.getD i []).length))] ++ (List.range 3).map fun i ↦ (oP i, 0x29000, pad 0x29000 (ops.getD i []))

def regsQ : List (BitVec 64 × Nat) := [(fA 960, 240), (fA 1200, 8), (fA 1208, 8), (fA 1216, 8), (fA 1224, 8), (fA 1232, 8), (fA 1240, 8), (aOs, 96), (oP 0, 0x29000), (oP 1, 0x29000), (oP 2, 0x29000)]

theorem regsQ_ok : LayOk regsQ ∧ ∀ r ∈ regsQ, ((fA 960).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (fA 960).toNat + 288) ∨ r ∈ newQ := by decide +kernel

/-- What is not in the `ProverState` is off it. -/
theorem ps_free : ∀ r ∈ regsFix ++ (regsLive ++ (regsCall ++ (regsIn ++ regsO))) ++ (regsX ++ regsV ++ regsP), r ∈ moreB ++ newB ∨ r ∈ newO ++ (newX ++ newV ++ newR) ∨ r.1.toNat + r.2 ≤ (fA 960).toNat ∨ (fA 960).toNat + 288 ≤ r.1.toNat ∨
    ((fA 960).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (fA 960).toNat + 288) := by decide +kernel

section
variable {W : Witness} {z : List E × E} {ps : ProverState} {q : List K} {a : BalanceArgs} {s : BusState} {xi : E} {ret rb : Nat} {sp5 : Sponge} {pf pf' B : List UInt8} {cs : List ProverAsm.Statement.Whir.StackPoint} {o : ProverAsm.Model.Orch.OutputClaim}
    {g : Nat → UInt64} {op : ProverAsm.Model.KeccakGkr.Opening} {ops : List (List UInt8)}

theorem ops_get (ho : ∀ x ∈ ops, x.length ≤ 0x29000) (i : Nat) : (ops.getD i []).length ≤ 0x29000 := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : ops[i]? with _ | x
  · exact Nat.zero_le _
  · exact ho x (List.mem_of_getElem? h)

theorem t_len (hB : B.length = 240) (hn : ops.length ≤ 3) (ho : ∀ x ∈ ops, x.length ≤ 0x29000) : ∀ e ∈ newT B pf ops, e.2.2.length = e.2.1 := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hB
    · exact length_w _
    · exact length_w _
    · exact length_w _
    · exact length_w _
    · exact length_w _
    · exact length_w _
    · exact pad_len (by rw [chunks_len (s := 24) _ fun _ _ ↦ length_hdr _ _ _]; omega)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact pad_len (ops_get ho i)

/-- The bytes at the return, from those of the call with the proof `pf'`. -/
def backL (es : List Ent) (B pf' : List UInt8) (ops : List (List UInt8)) : List Ent := es.filter (fun e ↦ ¬ InPs e) ++ newT B pf' ops

/-- **The blocks and the bytes at the return.** -/
theorem partsQ (P : Parts W sizesP ownP (((restU W z ps q a s xi ret sp5 pf' cs o ++ witE g) ++ opE op) ++ callP z op rb)) (hB : B.length = 240) (hn : ops.length ≤ 3) (ho : ∀ x ∈ ops, x.length ≤ 0x29000) :
    Parts W (sizesP ++ sizesB) (ownP ++ newQ) (backL (((restU W z ps q a s xi ret sp5 pf' cs o ++ witE g) ++ opE op) ++ callP z op rb) B pf' ops) := by
  have P' := P.sub (es' := ((((restU W z ps q a s xi ret sp5 pf' cs o ++ witE g) ++ opE op) ++ callP z op rb)).filter (fun e ↦ ¬ InPs e)) List.filter_sublist fun o ho ↦ by
    refine List.mem_filter.2 ⟨P.saved o ho, decide_eq_true ?_⟩
    have : ∀ o ∈ [2888, 2896, 2904, 2912, 2920, 2928], ¬ ((fA 960).toNat ≤ (fA o).toNat ∧ (fA o).toNat + 8 ≤ (fA 960).toNat + 288) := by decide
    exact this o ho
  refine P'.grow next_p newQ_eq.2.1 newQ_eq.2.2.1 newQ_eq.2.2.2.1 newQ_eq.2.2.2.2 (t_len hB hn ho) (by show LayOk regsQ; exact regsQ_ok.1) fun e he ↦ ?_
  have h : (e.1, e.2.1) ∈ regsQ := List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
  refine (regsQ_ok.2 _ h).imp (fun ⟨h1, h2⟩ ↦ ?_) id
  have e0 : (fA 960).toNat = 0x3FE850 := by decide
  dsimp only at h1 h2
  refine ⟨by omega, fun e' he' ↦ ?_⟩
  obtain ⟨he', hx⟩ := List.mem_filter.1 he'
  have hx : ¬ InPs e' := of_decide_eq_true hx
  have h' : (e'.1, e'.2.1) ∈ regsU ++ regsX ++ regsV ++ regsP := by
    rw [← places_u (W := W) (z := z) (ps := ps) (q := q) (a := a) (s := s) (xi := xi) (ret := ret) (sp4 := sp5) (pf := pf') (cs := cs) (o := o), ← places_wit (g := g), ← places_op (op := op), ← places_p (z := z) (op := op) (rb := rb), ← List.map_append, ← List.map_append, ← List.map_append]
    exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he'
  have key : (e'.1, e'.2.1) ∈ regsFix ++ (regsLive ++ (regsCall ++ (regsIn ++ regsO))) ++ (regsX ++ regsV ++ regsP) ∨ (e'.1, e'.2.1) ∈ ownC := by
    unfold regsU at h'
    simp only [List.mem_append] at h' ⊢
    tauto
  rcases key with h | h
  · rcases ps_free _ h with h | h | h | h | h
    · exact .inl (ownK_P (ownT_K ((ownT_iff _).2 ((List.mem_append.1 h).imp (List.mem_append_right _) id))))
    · refine .inl ?_
      simp only [List.mem_append] at h ⊢
      tauto
    · dsimp only at h
      exact .inr (.inl (by omega))
    · dsimp only at h
      exact .inr (.inr (by omega))
    · exact absurd h hx
  · exact .inl (ownK_P (ownT_K ((ownT_iff _).2 (.inl (List.mem_append_left _ h)))))

/-- The bytes that both lists have, and what else may be there. -/
theorem common_q {e : Ent} (he : e ∈ ((restU W z ps q a s xi ret sp5 pf cs o ++ witE g) ++ opE op) ++ callP z op rb) :
    e ∈ ((restU W z ps q a s xi ret sp5 pf' cs o ++ witE g) ++ opE op) ++ callP z op rb ∨ InPs e ∨ (e.1, e.2.1) = (aPf, 0x100000) := by
  rcases List.mem_append.1 he with he | he
  swap
  · exact .inl (List.mem_append_right _ he)
  rcases List.mem_append.1 he with he | he
  swap
  · exact .inl (List.mem_append_left _ (List.mem_append_right _ he))
  rcases List.mem_append.1 he with he | he
  swap
  · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
  rcases List.mem_append.1 he with he | he
  swap
  · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))))
  rcases List.mem_append.1 he with he | he
  · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))))
  rcases List.mem_append.1 he with he | he
  · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ he))))))
  rcases List.mem_append.1 he with he | he
  swap
  · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))))))
  simp only [callE, trE, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)))))))
  · exact .inr (.inr rfl)
  · exact .inr (.inl (by unfold InPs; dsimp only; decide))
  · exact .inr (.inl (by unfold InPs; dsimp only; decide))
  · exact .inr (.inl (by unfold InPs; dsimp only; decide))
  · exact .inr (.inl (by unfold InPs; dsimp only; decide))

/-- **The transcript in memory.** -/
theorem state_to {d : DataMem} {sp' : Sponge} (T : ∀ e ∈ newT B pf' ops, HoldsAt d e.1 e.2.2) (hpf : HoldsAt d aPf (pad 0x100000 pf')) (hB : ProverAsm.Statement.Transcript.StateBytes B sp') (hp : pf'.length ≤ 0x100000) (hn : ops.length ≤ 3)
    (ho : ∀ x ∈ ops, x.length ≤ 0x29000) : ProverAsm.Statement.Whir.ProverStateAt d (fA 960) sp' pf' ops (bufsQ ops.length) := by
  have u : ∀ {o v : Nat} (i : Nat), (newT B pf' ops)[i]? = some (fA o, 8, w v) → v < 2 ^ 64 → UsizeAt d (fA o) v := fun i h hv ↦ usizeAt_of (T _ (List.mem_of_getElem? h)) hv
  have e1 : aPf.toNat = 0x11245be0 := by decide
  have pk : ∀ i < 3, oP i ≠ 0 ∧ (oP i).toNat + 0x29000 ≤ 2 ^ 63 := by decide
  unfold ProverAsm.Statement.Whir.ProverStateAt VecBytesAt
  simp only [fo, Nat.reduceAdd]
  refine ⟨⟨B, hB, T (fA 960, 240, B) (List.mem_of_getElem? (i := 0) rfl)⟩, ⟨u (v := 0x100000) 1 rfl (by decide), u (v := aPf.toNat) 2 rfl (by decide), u (v := pf'.length) 3 rfl (by omega), hp, by show 0x100000 < 2 ^ 63; decide, by show aPf ≠ 0; decide,
      noWrap_of (by show aPf.toNat + _ ≤ _; omega), pad_at hpf⟩,
    u (v := 4) 4 rfl (by decide), u (v := aOs.toNat) 5 rfl (by decide), u (v := ops.length) 6 rfl (by omega), by show ops.length ≤ 4; omega, by show 4 < 2 ^ 63; decide, by show aOs ≠ 0; decide, by show aOs.toNat % 8 = 0; decide,
    noWrap_of (by show aOs.toNat + 24 * ops.length ≤ 2 ^ 64; have : aOs.toNat = 0x11951100 := rfl; omega), by show ((List.range ops.length).map _).length = _; rw [List.length_map, List.length_range], fun i hi hi' ↦ ?_⟩
  have h3 : i < 3 := by omega
  have g := chunks_at (s := 24) ops.length (fun _ _ ↦ length_hdr _ _ _) (pad_at (T (aOs, 96, pad 96 (chunks ops.length fun i ↦ hdr 0x29000 (oP i) (ops.getD i []).length)) (List.mem_of_getElem? (i := 7) rfl))) i hi
  have e2 : (bufsQ ops.length).each[i] = (oP i, 0x29000) :=
    (List.getElem_of_eq (show (bufsQ ops.length).each = (List.range ops.length).map fun i ↦ (oP i, 0x29000) from rfl) hi').trans (by rw [List.getElem_map, List.getElem_range])
  have e3 : ops.getD i [] = ops[i] := List.getD_eq_getElem _ _ hi
  have hl := ops_get ho i
  rw [e2]
  rw [e3] at g hl
  unfold hdr at g
  obtain ⟨g12, g3⟩ := holdsAt_append g
  obtain ⟨g1, g2⟩ := holdsAt_append g12
  rw [length_w] at g2
  rw [List.length_append, length_w, length_w] at g3
  have hb := pad_at (T (oP i, 0x29000, pad 0x29000 (ops.getD i [])) (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 h3, rfl⟩)))
  rw [e3] at hb
  exact ⟨usizeAt_of g1 (show 0x29000 < 2 ^ 64 by decide), usizeAt_of g2 (oP i).isLt, usizeAt_of g3 (by omega), hl, by show 0x29000 < 2 ^ 63; decide, (pk i h3).1, noWrap_of (by have := (pk i h3).2; dsimp only; omega), hb⟩

end

/-! ## The state -/

/-- The registers at the return. -/
def regsB (al : Nat) : Reg64s := { rsp := 0x3FE490, rbp := 42, r12 := 0x8000000000000000, rax := ⟨BitVec.ofNat 64 al⟩ }

theorem regs_open (al n : Nat) (a b : DataMem) : ∀ r, calleeSaved r = true → reg (mB (regsB al) a) r = reg (mB (regsO' n) b) r := fun r hr ↦ by
  cases r <;> first | exact absurd hr (by decide) | rfl

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim}
  {sp4 sp5 : Sponge} {bytes b3 : List UInt8} {ret : Nat} {g : Nat → UInt64} {op : ProverAsm.Model.KeccakGkr.Opening}

/-- **`pcs::open` can have returned**, with any transcript of these sizes. -/
theorem Now.back_exists (P : Now G C σ d W z ps sp q s xi chi r o sp4 bytes ret g op sp5 b3) (al : Nat) {sp' : Sponge} {pf' : List UInt8} {ops : List (List UInt8)} (hs : sp'.pending.length ≤ rateScalars) (hp : pf'.length ≤ 0x100000)
    (hn : ops.length ≤ 3) (ho : ∀ x ∈ ops, x.length ≤ 0x29000) :
    let m := mB (regsO' (nP W z ps sp s xi chi r)) (dmP d W z ps sp q s xi chi r o bytes ret g op sp5 b3)
    let gv := takenP ++ [(aZ, 384)] ++ [(aPf, 0x100000)]
    ∃ σ2 d2, Back ProverAsm.Witness.States.holeLib (sC - 2944) (held σ) 2 pE wE tbP cellW (scW C) gv ((fA 960, 288) :: gv) m (held σ2) (bufsQ ops.length).blocks ⟨mB (regsB al) d2, retOf m⟩ ∧
      ProverAsm.Statement.Whir.ProverStateAt d2 (fA 960) sp' pf' ops (bufsQ ops.length) ∧ PoolReady (held σ2) 2 pE wE cellW (scW C) d2 ∧ (held σ2).tls 1 ≠ 0 := by
  intro m gv
  obtain ⟨B, hB⟩ : ∃ B, ProverAsm.Statement.Transcript.StateBytes B sp' := ⟨_, hs, List.replicate 24 0, List.length_replicate, rfl⟩
  have V := P.vals
  have T := partsQ (B := B) (ops := ops) (partsP (rb := ringBlock W.layout.stackLog W.layout) (partsV (op := op) (partsK (g := g) (partsO (a := argsE W ps sp) (xi := xi) (ret := ret) V.base rfl V.point P.good hp open_few (open_ok V) (out_ok V))) P.point P.slices))
    (NativeProver.Transcript.length_stateBytes hB) hn ho
  obtain ⟨σ2, d2, M, Q⟩ := step_exists P.proc T
  have low := P.low
  have hM := M.from'
  rw [next_p, newQ_eq.2.1] at hM
  have e0 : (fA 960).toNat = 0x3FE850 := by decide
  have inPs : ∀ {e : Ent}, InPs e → ∀ p, InRange e.1 e.2.1 p → InRegions ((fA 960, 288) :: gv) p := fun {e} h p hx ↦ by
    unfold InPs at h
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hx
    exact ⟨_, List.mem_cons_self, (NativeRustcX64.Sym.inRange_iff (by rw [e0]; decide)).2 (by dsimp only; omega)⟩
  have inPf : ∀ {e : Ent}, (e.1, e.2.1) = (aPf, 0x100000) → ∀ p, InRange e.1 e.2.1 p → InRegions ((fA 960, 288) :: gv) p := fun {e} h p hx ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1, h2] at hx
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.2 rfl)), hx⟩
  have hf : ∀ b ∈ (bufsQ ops.length).blocks, _ := (bufsQ_ok ops.length (Nat.lt_succ_of_le hn)).2
  refine ⟨σ2, _, step_back (R1 := regsO' (nP W z ps sp s xi chi r)) (R2 := regsB al) P.proc Q M (fun e he ↦ ?_) (fun e he ↦ ?_) (show (0x3FE490#64 : BitVec 64) = 0x3FE488#64 + 8#64 by decide) (regs_open _ _ _ _) (fun b hb ↦ ?_) (fun b hb h1 ↦ ?_) (bufsQ_ok ops.length (Nat.lt_succ_of_le hn)).1.2
      fun b hb ↦ ?_, state_to (fun e he ↦ Q.holds (List.mem_append_right _ he)) ?_ hB hp hn ho, Q.now.ready, Q.now.second⟩
  · rcases common_q (pf' := pf') he with h | h | h
    · by_cases hx : InPs e
      · exact .inr fun p hp ↦ .inl (inPs hx p hp)
      · exact .inl (List.mem_append_left _ (List.mem_filter.2 ⟨h, decide_eq_true hx⟩))
    · exact .inr fun p hp ↦ .inl (inPs h p hp)
    · exact .inr fun p hp ↦ .inl (inPf h p hp)
  · rcases List.mem_append.1 he with he | he
    · rcases common_q (pf' := ps.proof ++ (bytes ++ b3)) (List.mem_filter.1 he).1 with h | h | h
      · exact .inl h
      · exact .inr fun p hp ↦ .inl (inPs h p hp)
      · exact .inr fun p hp ↦ .inl (inPf h p hp)
    · refine .inr fun p hx ↦ ?_
      have h : (e.1, e.2.1) ∈ regsQ := List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
      rcases regsQ_ok.2 _ h with h | h
      · exact .inl (inPs h p hx)
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
        exact .inr (hM _ h i hi)
  · rcases (hf b hb).1 with rfl | h
    · exact List.mem_append_left _ (ownK_P aPf_K)
    · exact List.mem_append_right _ h.1
  · rcases (hf b hb).1 with rfl | h
    · exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    · have h2 := (blocksAt_at sizesP 0x10100750 (by rw [next_p]; decide) b ((P.proc.parts.blocks b).2 h1)).2
      have h3 := (hf b hb).2
      rw [next_p] at h2
      omega
  · obtain ⟨-, h1, h2, h3⟩ := hf b hb
    refine low.offStack (by unfold NoWrap; omega) h3 fun p hp ↦ .inr ?_
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hp
    omega
  · refine Q.holds (e := (aPf, 0x100000, pad 0x100000 pf')) (List.mem_append_left _ (List.mem_filter.2 ⟨?_, decide_eq_true (by unfold InPs; dsimp only; decide)⟩))
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))

end

#guard_axioms Now.back_exists

end ProverAsm.Witness.OpeningCut
