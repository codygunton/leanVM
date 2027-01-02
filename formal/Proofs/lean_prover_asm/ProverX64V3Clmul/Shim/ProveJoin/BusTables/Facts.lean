import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Values
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Values
import ProverAsm.Model.Witness.Columns.Targets
import ProverAsm.Model.Witness.Columns.Tiling
import ProverAsm.Model.OrchA.BusFollows.Gkr
import ProverAsm.Model.KeccakGkr.Stage.Follows
import ProverAsm.Model.Orch.Prefix
import ProverAsm.Model.Transcript.Prover
import ProverAsm.Model.Whir.Induce.LanesEquiv
import ProverAsm.Model.Witness.Columns.Witness
import ProverAsm.Heavy

/-!
# The sizes of the six table inputs, and of the transcript so far

For an honest run: the proof is short (`proof_short`), each table's form has a product (`input_prods_pos`), two columns of the tables that are committed have disjoint places in the stack (`placed_apart`), and a table has few words
(`table_words`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages

/-! ## What a script sends -/

/-- **A run of `S` sends at most `n` scalars**, and its result has `Q`. -/
def Short {α : Type} (n : Nat) (S : Script α) (Q : α → Prop) : Prop := ∀ sp a sp' bs, transcriptRun S sp = some (a, sp', bs) → bs.length ≤ 24 * n ∧ Q a

theorem Short.ret {α : Type} {a : α} {n : Nat} {Q : α → Prop} (h : Q a) : Short n (.ret a) Q := fun sp a' sp' bs hr ↦ by
  obtain ⟨rfl, -, rfl⟩ : a = a' ∧ sp = sp' ∧ [] = bs := by simpa [transcriptRun] using hr
  exact ⟨Nat.zero_le _, h⟩

theorem Short.bind {α β : Type} {S : Script α} {f : α → Script β} {n m : Nat} {Q : α → Prop} {Q' : β → Prop} (h : Short n S Q) (h' : ∀ a, Q a → Short m (f a) Q') : Short (n + m) (S.bind f) Q' := fun sp b sp' bs hr ↦ by
  rw [ProverAsm.Contract.Bus.transcriptRun_bind] at hr
  obtain ⟨⟨a, s1, b1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨b', s2, b2⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨rfl, rfl, rfl⟩ : b' = b ∧ s2 = sp' ∧ b1 ++ b2 = bs := by simpa using h4
  obtain ⟨l1, q1⟩ := h _ _ _ _ h1
  obtain ⟨l2, q2⟩ := h' a q1 _ _ _ _ h3
  exact ⟨by rw [List.length_append]; omega, q2⟩

theorem Short.mono {α : Type} {S : Script α} {n m : Nat} {Q Q' : α → Prop} (h : Short n S Q) (hn : n ≤ m) (hq : ∀ a, Q a → Q' a) : Short m S Q' := fun sp a sp' bs hr ↦ by
  obtain ⟨h1, h2⟩ := h sp a sp' bs hr
  exact ⟨by omega, hq a h2⟩

theorem short_sample : Short 0 Script.sampleE fun _ ↦ True := fun sp a sp' bs hr ↦ by
  have : bs = [] := by
    have := hr
    simp only [Script.sampleE, transcriptRun, Option.some.injEq, Prod.mk.injEq] at this
    exact this.2.2.symm
  subst this
  exact ⟨Nat.zero_le _, trivial⟩

theorem short_send (x : E) : Short 1 (Script.sendE x) fun _ ↦ True := fun sp a sp' bs hr ↦ by
  have : bs = x.toBytes ++ [] := by
    have := hr
    simp only [Script.sendE, transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    exact this.2.2.symm
  subst this
  rw [List.append_nil, ProverAsm.Bus.X64.ProductsInto.E.toBytes_length]
  exact ⟨le_rfl, trivial⟩

theorem short_list : ∀ xs : List E, Short xs.length (Script.sendList xs) fun _ ↦ True
  | [] => .ret trivial
  | x :: xs => fun sp a sp' bs hr ↦ by
    obtain ⟨⟨a', s1, b1⟩, h1, h2⟩ := Option.map_eq_some_iff.mp (show (transcriptRun (Script.sendList xs) (ProverAsm.Statement.Transcript.observed sp x)).map (fun r ↦ (r.1, r.2.1, x.toBytes ++ r.2.2)) = some (a, sp', bs) from hr)
    obtain ⟨-, -, rfl⟩ : a' = a ∧ s1 = sp' ∧ x.toBytes ++ b1 = bs := by simpa using h2
    have := (short_list xs _ _ _ _ h1).1
    refine ⟨?_, trivial⟩
    rw [List.length_append, ProverAsm.Bus.X64.ProductsInto.E.toBytes_length, List.length_cons]
    omega

theorem short_samples : ∀ n : Nat, Short 0 (Script.sampleN n) fun ys ↦ ys.length = n
  | 0 => .ret rfl
  | n + 1 => short_sample.bind (n := 0) (m := 0) (f := fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs)) fun _ _ ↦ (short_samples n).bind (m := 0) fun _ h ↦ .ret (congrArg (· + 1) h)

/-- A sumcheck whose rounds send at most `c` scalars, with an invariant of its state by the rounds left. -/
theorem short_sumcheck {σ : Type} {round : σ → List E} {fold : σ → E → σ} {c : Nat} (I : Nat → σ → Prop) (hr : ∀ mode st, (wire mode (round st)).length ≤ c) (hf : ∀ n st r, I (n + 1) st → I n (fold st r)) :
    ∀ (ms : List (Option E)) (st : σ), I ms.length st → Short (c * ms.length) (sumcheckBy round fold ms st) fun r ↦ r.1.length = ms.length ∧ I 0 r.2
  | [], _, h => .ret ⟨rfl, h⟩
  | m :: ms, st, h => by
    refine Short.mono (n := c + (0 + (c * ms.length + 0))) ?_ (by rw [List.length_cons, Nat.mul_succ]; omega) fun _ h ↦ h
    refine ((short_list _).mono (hr m st) fun _ h ↦ h).bind fun _ _ ↦ short_sample.bind fun x _ ↦ (short_sumcheck I hr hf ms _ (hf _ _ x h)).bind fun r h ↦ .ret ⟨congrArg (· + 1) h.1, h.2⟩

theorem wire_length (m : Option E) (l : List E) : (wire m l).length ≤ l.length + 1 := by
  cases m with
  | none => show (_ :: l.drop 2).length ≤ _; rw [List.length_cons, List.length_drop]; omega
  | some => show (l.drop 1).length ≤ _; rw [List.length_drop]; omega

/-- A step of the trees' walk, of one or two levels. -/
theorem short_step {t₀ t₁ t₂ : Array E} {h : Nat} (hh : h ≤ 2) (s : GkrState) (hs : ProverAsm.Model.OrchA.BusFollows.StepSizes h s.point.length ⟨t₀, t₁, t₂, s.point⟩) :
    Short (6 * s.point.length + 12) (gkrStepA t₀ t₁ t₂ h s) fun s' ↦ s'.point.length = h + s.point.length := by
  have h4 : 2 ^ h ≤ 4 := Nat.pow_le_pow_right (by decide) hh
  have hl := List.length_map (as := s.point) (some : E → Option E)
  unfold gkrStepA
  refine Short.mono (n := 0 + (6 * s.point.length + (4 + (4 + (4 + (0 + 0)))))) ?_ (by omega) fun _ h ↦ h
  refine short_sample.bind fun c _ ↦ ?_
  have hS := short_sumcheck (round := gkrRound h c) (fold := gkrFold h) (c := 6) (ProverAsm.Model.OrchA.BusFollows.StepSizes h) (fun mode st ↦ (wire_length _ _).trans (by rw [ProverAsm.Model.OrchA.BusFollows.length_gkrRound]; omega))
    (fun n st r hst ↦ ProverAsm.Model.OrchA.BusFollows.stepSizes_fold h n st r hst) (s.point.map some) ⟨t₀, t₁, t₂, s.point⟩ (by rw [hl]; exact hs)
  rw [hl] at hS
  refine hS.bind fun r hr ↦ ?_
  obtain ⟨hr1, h0, h1, h2⟩ := hr
  rw [Nat.add_zero] at h0 h1 h2
  refine ((short_list _).mono (by rw [Array.length_toList, h0]; exact h4) fun _ h ↦ h).bind fun _ _ ↦ ((short_list _).mono (by rw [Array.length_toList, h1]; exact h4) fun _ h ↦ h).bind fun _ _ ↦
    ((short_list _).mono (by rw [Array.length_toList, h2]; exact h4) fun _ h ↦ h).bind fun _ _ ↦ (short_samples h).bind fun y hy ↦ .ret ?_
  show (y ++ r.1).length = _
  rw [List.length_append, hy, hr1]

theorem short_layers {A₀ A₁ A₂ : List (Array E)} {D : Nat} (hA : ProverAsm.Model.OrchA.BusFollows.LayerSizes A₀ A₁ A₂ D) :
    ∀ (n : Nat) (s : GkrState), n ≤ D → s.point.length = D - n → Short ((6 * D + 12) * n) (gkrLayersA A₀ A₁ A₂ n s) fun _ ↦ True
  | 0, s, _, hp => .ret trivial
  | 1, s, hn, hp => by
    have h1 : Short (6 * D + 12) (gkrStepA (A₀.getD 0 #[]) (A₁.getD 0 #[]) (A₂.getD 0 #[]) 1 s) fun _ ↦ True :=
      (short_step (by omega) s (ProverAsm.Model.OrchA.BusFollows.stepSizes_layer hA (k := 0) (by omega) (by omega))).mono (by omega) fun _ _ ↦ trivial
    rw [Nat.mul_one]
    exact h1.bind (m := 0) (Q' := fun _ ↦ True) fun _ _ ↦ .ret trivial
  | n + 2, s, hn, hp => by
    have e1 : (6 * D + 12) * (n + 2) = (6 * D + 12) + (6 * D + 12) * (n + 1) := by rw [Nat.mul_succ _ (n + 1), Nat.add_comm]
    have e2 : (6 * D + 12) * (n + 1) = (6 * D + 12) * n + (6 * D + 12) := Nat.mul_succ _ _
    show Short _ (if n % 2 = 1 then (gkrStepA _ _ _ 1 s).bind (gkrLayersA A₀ A₁ A₂ (n + 1)) else (gkrStepA _ _ _ 2 s).bind (gkrLayersA A₀ A₁ A₂ n)) _
    rw [e1]
    split
    · exact ((short_step (by omega) s (ProverAsm.Model.OrchA.BusFollows.stepSizes_layer hA (k := n + 1) (by omega) (by omega))).mono (m := 6 * D + 12) (by omega) fun _ h ↦ h).bind fun a h ↦ short_layers hA (n + 1) a (by omega) (by omega)
    · refine Short.mono (n := (6 * D + 12) + (6 * D + 12) * n) ?_ (by omega) fun _ h ↦ h
      exact ((short_step (by omega) s (ProverAsm.Model.OrchA.BusFollows.stepSizes_layer hA (k := n) (by omega) (by omega))).mono (m := 6 * D + 12) (by omega) fun _ h ↦ h).bind fun a h ↦ short_layers hA n a (by omega) (by omega)

/-- **The bus sends few scalars**, in the depth of its trees. -/
theorem short_bus {L : Layout} (hB : ∃ hs rs, busBlocks hs rs = (L.push, L.pull, L.count)) (cols : Array (Array K)) : Short (2 + (6 * busDepth L + 12) * busDepth L + 30) (busAt L cols 3) fun _ ↦ True := by
  have hS := fun w beta ↦ ProverAsm.Model.OrchA.BusFollows.size_specLeaves L hB cols w beta
  refine Short.mono (n := ((0 + (0 + 0)) + ((2 + (6 * busDepth L + 12) * busDepth L) + 0) + (5 + 0)) + ((1 + (4 * busBits + 1)) + 0)) ?_ (by show _ + ((1 + (4 * 4 + 1)) + 0) ≤ _; omega) fun _ h ↦ h
  refine Short.bind (Q := fun _ ↦ True) (Short.bind (Q := fun _ ↦ True) (Short.bind (Q := fun _ ↦ True) ?_ fun s _ ↦ ?_) fun s _ ↦ ?_) fun s _ ↦ ?_
  · exact (short_samples _).bind fun _ _ ↦ short_sample.bind fun _ _ ↦ .ret trivial
  · refine Short.bind (Q := fun _ ↦ True) ?_ fun _ _ ↦ .ret trivial
    obtain ⟨h0, h1, h2⟩ := hS s.w s.beta
    have hA : ProverAsm.Model.OrchA.BusFollows.LayerSizes (treeLayers (busDepth L) (sideLeaves L cols s.w s.beta 0)) (treeLayers (busDepth L) (sideLeaves L cols s.w s.beta 1)) (treeLayers (busDepth L) (sideLeaves L cols s.w s.beta 2)) (busDepth L) :=
      fun k hk ↦ ⟨ProverAsm.Model.OrchA.BusFollows.size_treeLayers_pow h0 hk, ProverAsm.Model.OrchA.BusFollows.size_treeLayers_pow h1 hk, ProverAsm.Model.OrchA.BusFollows.size_treeLayers_pow h2 hk⟩
    refine Short.mono (n := (1 + (1 + ((6 * busDepth L + 12) * busDepth L + 0))) + 0) ?_ (by omega) fun _ h ↦ h
    refine Short.bind (Q := fun _ ↦ True) ?_ fun _ _ ↦ .ret trivial
    exact (short_send _).bind fun _ _ ↦ (short_send _).bind fun _ _ ↦ (short_layers hA _ _ le_rfl (by simp)).bind fun _ _ ↦ .ret trivial
  · exact ((short_list _).mono le_rfl fun _ h ↦ h).bind fun _ _ ↦ .ret trivial
  · refine Short.bind (Q := fun _ ↦ True) ?_ fun _ _ ↦ .ret trivial
    refine (short_send _).bind fun _ _ ↦ ?_
    have := short_sumcheck (round := prodRound) (fold := prodFold) (c := 4) (fun _ _ ↦ True) (fun mode st ↦ (wire_length _ _).trans (by rw [ProverAsm.Model.KeccakGkr.Stage.length_prodRound])) (fun _ _ _ h ↦ h) (List.replicate busBits none) (s.w.toArray, bytecodeSlotsA L.bytecode.toArray L.logBytecode (s.point.take L.logBytecode)) trivial
    rw [List.length_replicate] at this
    exact this.bind fun _ _ ↦ short_send _

/-- The trees are not deep, for a memory, a bytecode and push blocks of at most `2 ^ 30` rows, and at most 64 of these blocks. -/
theorem depth_le_of {L : Layout} (h1 : L.logMemory ≤ 30) (h2 : L.logBytecode ≤ 30) (h3 : ∀ b ∈ L.push, b.logRows ≤ 30) (h4 : L.push.length ≤ 64) : busDepth L ≤ 37 := by
  unfold busDepth
  rw [ProverAsm.Model.OrchA.BusFollows.busLayout_depth]
  refine ProverAsm.Model.Hints.log2Ceil_le ?_
  rw [ProverAsm.Model.OrchA.BusFollows.total_sideLogs]
  have hs : ∀ l : List BusBlock, (∀ b ∈ l, b.logRows ≤ 30) → (l.map fun b ↦ 2 ^ b.logRows).sum ≤ l.length * 2 ^ 30 := fun l ↦ by
    induction l with
    | nil => intro _; simp
    | cons b l ih =>
      intro h
      have h5 := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
      have h6 : 2 ^ b.logRows ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (h b List.mem_cons_self)
      rw [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have h5 := hs L.push h3
  have h6 : 2 ^ L.logMemory ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) h1
  have h7 : 2 ^ L.logBytecode ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) h2
  have h8 : L.push.length ≤ 64 := h4
  have h9 : ProverAsm.Model.Bus.Leaves.total [0, L.logMemory, L.logBytecode] = 1 + (2 ^ L.logMemory + (2 ^ L.logBytecode + 0)) := rfl
  rw [h9]
  omega

/-- The trees are not deep. -/
theorem depth_le {L : Layout} (h : LayoutBounded L) : busDepth L ≤ 37 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  exact depth_le_of h1 h2 (fun b hb ↦ h3 b (by simp [hb])) h4

theorem depth_pos (L : Layout) : 0 < busDepth L := by
  by_contra h0
  have h := ProverAsm.Model.Hints.le_pow_log2Ceil (ProverAsm.Model.Bus.Leaves.total (sideLogs [0, L.logMemory, L.logBytecode] L.push))
  have e : log2Ceil _ = busDepth L := (ProverAsm.Model.OrchA.BusFollows.busLayout_depth _ _).symm
  rw [e, show busDepth L = 0 by omega, ProverAsm.Model.OrchA.BusFollows.total_sideLogs, show ProverAsm.Model.Bus.Leaves.total [0, L.logMemory, L.logBytecode] = 1 + (2 ^ L.logMemory + (2 ^ L.logBytecode + 0)) from rfl, Nat.pow_zero] at h
  have := Nat.two_pow_pos L.logMemory
  have := Nat.two_pow_pos L.logBytecode
  omega

/-! ## The proof at the bus -/

theorem addScalars_length (π : KeccakState → KeccakState) : ∀ (xs : List E) (p : ProverAsm.Model.Transcript.ProverState), (p.addScalars π xs).proof.length = p.proof.length + 24 * xs.length
  | [], _ => by rw [ProverAsm.Model.Transcript.ProverState.addScalars, List.foldl_nil, List.length_nil]; rfl
  | y :: ys, p => by
    rw [ProverAsm.Model.Transcript.ProverState.addScalars, List.foldl_cons]
    refine (addScalars_length π ys (p.addScalar π y)).trans ?_
    rw [ProverAsm.Model.Transcript.addScalar_proof, List.length_append, ProverAsm.Bus.X64.ProductsInto.E.toBytes_length, List.length_cons]
    omega

theorem ood_length (π : KeccakState → KeccakState) (stack : Array K) : ∀ (n : Nat) (ps : ProverAsm.Model.Transcript.ProverState) (k : List E → List E) (r : (List E × E) × ProverAsm.Model.Transcript.ProverState),
    ProverAsm.Model.Whir.Recursive.play π ((Script.sampleN n).bind fun z ↦ (Script.sendE (mleK stack (k z))).bind fun _ ↦ .ret (k z, mleK stack (k z))) ps = some r → r.2.proof.length = ps.proof.length + 24
  | 0, ps, k, r, h => by
    obtain rfl := Option.some.inj h
    show (ps.addScalar π _).proof.length = _
    rw [ProverAsm.Model.Transcript.addScalar_proof, List.length_append, ProverAsm.Bus.X64.ProductsInto.E.toBytes_length]
  | n + 1, ps, k, r, h => by
    rw [Script.sampleN_succ_bind] at h
    refine (ood_length π stack n _ (fun z ↦ k (_ :: z)) r h).trans ?_
    rw [ProverAsm.Model.Transcript.sample_proof]

theorem ood_point (π : KeccakState → KeccakState) (stack : Array K) (j : Nat) : ∀ (n : Nat) (ps : ProverAsm.Model.Transcript.ProverState) (k : List E → List E) (r : (List E × E) × ProverAsm.Model.Transcript.ProverState), (∀ l, (k l).length = l.length + j) →
    ProverAsm.Model.Whir.Recursive.play π ((Script.sampleN n).bind fun z ↦ (Script.sendE (mleK stack (k z))).bind fun _ ↦ .ret (k z, mleK stack (k z))) ps = some r → r.1.1.length = n + j
  | 0, ps, k, r, hk, h => by
    obtain rfl := Option.some.inj h
    exact hk []
  | n + 1, ps, k, r, hk, h => by
    rw [Script.sampleN_succ_bind] at h
    have := ood_point π stack (j + 1) n _ (fun z ↦ k (_ :: z)) r (fun l ↦ by rw [hk, List.length_cons]; omega) h
    omega

/-- The out-of-domain point has a coordinate for each variable of the stack. -/
theorem opened_point {π : KeccakState → KeccakState} {W : Witness} {ρ ht : Nat} {ps ps' : ProverAsm.Model.Transcript.ProverState} {z : List E × E} (h : opened π W ρ ht ps = some (z, ps')) : z.1.length = W.layout.stackLog := by
  unfold opened oodFast at h
  exact ood_point π _ 0 _ _ id _ (fun _ ↦ rfl) h

theorem opened_length {π : KeccakState → KeccakState} {W : Witness} {ρ ht : Nat} {ps ps' : ProverAsm.Model.Transcript.ProverState} {z : List E × E} (h : opened π W ρ ht ps = some (z, ps')) : ps'.proof.length = ps.proof.length + 24 * (W.announce ρ).length + 32 + 24 := by
  unfold opened oodFast at h
  refine (ood_length π _ _ _ id _ h).trans ?_
  rw [ProverAsm.Model.Transcript.addRoot_proof, List.length_append, addScalars_length, ProverAsm.Commit.X64.Finish.length_digestBytes]

/-- The proof before the bus is short: eight sizes, a root and a value. -/
theorem start_short {x : ProverAsm.Statement.Input} {W : Witness} {z : List E × E} {ps : ProverAsm.Model.Transcript.ProverState} (h : Rows.BusStart x W z ps) : ps.proof.length ≤ 300 := by
  obtain ⟨⟨t, -, hW⟩, ho⟩ := h
  have hr : W.rows.length = 6 := (ProverAsm.Model.Orch.buildLayout_bounds (ProverAsm.Model.Orch.witness_buildLayout hW)).2.2
  have e := opened_length ho
  have e0 : (ProverAsm.Model.Transcript.ProverState.new keccakF1600 (LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords x.prog)) (LeanVM.publicInputDigest x.input)).proof.length = 0 := rfl
  have e1 : (W.announce x.rho).length = 8 := by
    unfold Witness.announce
    rw [List.length_map, List.length_append, List.length_cons, hr]
    rfl
  rw [e0, e1] at e
  omega

/-- **The proof is short** after the bus. -/
theorem proof_short {x : ProverAsm.Statement.Input} {W : Witness} {z : List E × E} {ps : ProverAsm.Model.Transcript.ProverState} (h : Rows.BusStart x W z ps) (hb : LayoutBounded W.layout) (hB : ∃ hs rs, busBlocks hs rs = (W.layout.push, W.layout.pull, W.layout.count))
    {cols : Array (Array K)} {sp sp' : Sponge} {s : BusState} {bytes : List UInt8} (hr : transcriptRun (busAt W.layout cols 3) sp = some (s, sp', bytes)) : (ps.proof ++ bytes).length < 2 ^ 32 := by
  have h1 := start_short h
  have h2 := (short_bus hB cols _ _ _ _ hr).1
  have h3 := depth_le hb
  have h4 : (6 * busDepth W.layout + 12) * busDepth W.layout ≤ 234 * 37 := Nat.mul_le_mul (by omega) h3
  rw [List.length_append]
  omega

/-! ## Each form has a product -/

open ProverAsm.Model.Bus.Balance (Block BusForm decomposeStep blockProds tableBlock LeafLayout)
open ProverAsm.Bus.X64.Balance.Decompose (sideBlks sideLay sideOwners sideW sideBeta forms0)

/-- Form `t` has at least `n` products. -/
def Prods (n t : Nat) (acc : Array BusForm × List (Nat × Nat)) : Prop := ∃ f, acc.1[t]? = some f ∧ n ≤ f.prods.length

section
variable {lay : LeafLayout} {zeta w : List E} {beta : E} {owners : List (Option (Nat × Nat))} {claims : List LeanVM.Protocol.Verifier.ColumnClaim} {t n : Nat}

theorem Prods.step {acc : Array BusForm × List (Nat × Nat)} (h : Prods n t acc) (bb : Block × Nat) : Prods (if (owners.getD bb.2 none).map (·.1) = some t then n + blockProds bb.1 else n) t (decomposeStep lay zeta w beta owners claims acc bb) := by
  obtain ⟨f, hf, hn⟩ := h
  unfold decomposeStep
  cases e : owners.getD bb.2 none with
  | none => exact ⟨f, hf, by simpa using hn⟩
  | some o =>
    obtain ⟨t', base⟩ := o
    by_cases ht : t' = t
    · subst ht
      refine ⟨ProverAsm.Model.Bus.Balance.tableBlockForm lay zeta w beta base bb.1 bb.2 f, by simp only [Array.getElem?_modify, ↓reduceIte, hf, Option.map_some], ?_⟩
      rw [ProverAsm.Model.Bus.Balance.tableBlockForm_prods]
      simp only [Option.map_some, ↓reduceIte]
      omega
    · refine ⟨f, by simp only [Array.getElem?_modify, ht, ↓reduceIte, hf], ?_⟩
      simp only [Option.map_some, Option.some.injEq, ht, ↓reduceIte]
      exact hn

theorem Prods.fold : ∀ (l : List (Block × Nat)) {acc : Array BusForm × List (Nat × Nat)}, Prods n t acc → Prods n t (l.foldl (decomposeStep lay zeta w beta owners claims) acc)
  | [], _, h => h
  | bb :: l, _, h => by
    refine Prods.fold l (let ⟨f, h1, h2⟩ := h.step bb; ⟨f, h1, ?_⟩)
    split at h2 <;> omega

theorem Prods.fold_mem {l : List (Block × Nat)} {acc : Array BusForm × List (Nat × Nat)} (h : Prods 0 t acc) {bb : Block × Nat} (hb : bb ∈ l) (ho : (owners.getD bb.2 none).map (·.1) = some t) (hp : 0 < blockProds bb.1) :
    Prods 1 t (l.foldl (decomposeStep lay zeta w beta owners claims) acc) := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hb
  rw [List.foldl_append, List.foldl_cons]
  refine Prods.fold l2 ?_
  obtain ⟨f, h1, h2⟩ := (Prods.fold (lay := lay) (zeta := zeta) (w := w) (beta := beta) (owners := owners) (claims := claims) l1 h).step (lay := lay) (zeta := zeta) (w := w) (beta := beta) (owners := owners) (claims := claims) bb
  rw [ho] at h2
  simp only [↓reduceIte] at h2
  exact ⟨f, h1, by omega⟩

end

/-- Each table pushes a tuple with a product. -/
theorem push_prods : ∀ t < 6, (tables.getD t default).opcode = t ∧ ((tables.getD t default).flushes.push.any fun c ↦ Nat.blt 0 (blockProds (tableBlock ⟨0, 0, c, (tables.getD t default).opcode⟩))) = true := by decide +kernel

/-- **The push side's form of each table has a product.** -/
theorem side_prods_pos {a : BalanceArgs} {s : BusState} {rows : List Nat} (hH : a.L.tableLogHeights.length = 6) (hR : rows.length = 6) (hB : busBlocks a.L.tableLogHeights rows = (a.L.push, a.L.pull, a.L.count)) {t : Nat} (ht : t < 6) :
    0 < (sideForm a s 0 t).prods.length := by
  have hti : t < tables.length := ht
  obtain ⟨hop, hc⟩ := push_prods t ht
  obtain ⟨c, hc, hp⟩ := List.any_eq_true.mp hc
  rw [show tables.getD t default = tables[t] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hti, Option.getD_some]] at hop hc hp
  have hb : (⟨a.L.tableLogHeights[t]'(by omega), rows[t]'(by omega), c, tables[t].opcode⟩ : BusBlock) ∈ a.L.push := by
    rw [show a.L.push = (busBlocks a.L.tableLogHeights rows).1 by rw [hB]]
    simp only [busBlocks]
    refine List.mem_flatMap.2 ⟨(tables[t], a.L.tableLogHeights[t]'(by omega), rows[t]'(by omega)), ?_, List.mem_map.2 ⟨c, hc, rfl⟩⟩
    have hz : t < (List.zip tables (List.zip a.L.tableLogHeights rows)).length := by simp; omega
    have := List.getElem_mem hz
    simpa [List.getElem_zip] using this
  obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hb
  have f0 : Prods 0 t (forms0, []) := by
    have h6 : t < forms0.size := by rw [show forms0.size = 6 from rfl]; exact ht
    exact ⟨forms0[t], Array.getElem?_eq_getElem h6, Nat.zero_le _⟩
  have key := f0.fold_mem (lay := sideLay a 0) (zeta := s.point) (w := sideW s.w 0) (beta := sideBeta s.beta 0) (owners := sideOwners a 0) (claims := []) (l := (sideBlks a 0).zipIdx) (bb := (tableBlock a.L.push[j], 3 + j)) ?_ ?_ ?_
  · obtain ⟨f, h1, h2⟩ := key
    unfold sideForm sideForms
    rw [Array.getD_eq_getD_getElem?, h1]
    exact h2
  · rw [List.mem_zipIdx_iff_getElem?]
    show (ProverAsm.Model.Bus.Balance.frameworkPush a.L.logMemory a.L.logBytecode ++ a.L.push.map tableBlock)[3 + j]? = _
    rw [List.getElem?_append_right (by show 3 ≤ _; omega)]
    show (a.L.push.map tableBlock)[3 + j - 3]? = _
    rw [Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  · show (((List.replicate 3 none ++ a.L.push.map fun b : BusBlock ↦ some (b.owner, globalColumnBases.getD b.owner 0)).getD (3 + j) none).map fun o : Nat × Nat ↦ o.1) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hj, hjb]
    exact congrArg some hop
  · rw [hjb]
    exact Nat.blt_eq.mp hp

/-- **Each input has a product.** -/
theorem input_prods_pos {a : BalanceArgs} {s : BusState} (xi : E) {rows : List Nat} (hH : a.L.tableLogHeights.length = 6) (hR : rows.length = 6) (hB : busBlocks a.L.tableLogHeights rows = (a.L.push, a.L.pull, a.L.count)) {t : Nat} (ht : t < 6) :
    0 < (inputForm a s xi t).prods.length := by
  have h := side_prods_pos (s := s) hH hR hB ht
  show 0 < (((List.map _ (sideForm a s 0 t).prods) ++ _) ++ _).length
  rw [List.length_append, List.length_append, List.length_map]
  omega

/-! ## Two columns are apart -/

section
open ProverAsm.Model.Witness.Columns

theorem blocks_apart {ks : List Nat} {c c' : Nat} (hc : c ∈ blockColsOf ks) (hc' : c' ∈ blockColsOf ks) (hne : c ≠ c') : offOf ks c + 2 ^ ks.getD c 0 ≤ offOf ks c' ∨ offOf ks c' + 2 ^ ks.getD c' 0 ≤ offOf ks c := by
  obtain ⟨order, hperm, -, -, hpre⟩ := stackOffsets_prefix ((blockColsOf ks).map (ks.getD · 0))
  have find : ∀ {c}, c ∈ blockColsOf ks → ∃ k, ∃ hk : k < order.length, order[k] = (blockColsOf ks).idxOf c ∧ offOf ks c = prefixSum (2 ^ ((blockColsOf ks).map (ks.getD · 0)).getD · 0) order k ∧ 2 ^ ((blockColsOf ks).map (ks.getD · 0)).getD order[k] 0 = 2 ^ ks.getD c 0 := fun {c} hc ↦ by
    have hi := List.idxOf_lt_length_iff.mpr hc
    have hm : (blockColsOf ks).idxOf c ∈ order := hperm.mem_iff.mpr (List.mem_range.mpr (by rw [List.length_map]; exact hi))
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem hm
    refine ⟨k, hk, e, ?_, ?_⟩
    · have := hpre k hk
      rw [e] at this
      exact this
    · rw [e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
      rfl
  obtain ⟨k, hk, e1, e2, e3⟩ := find hc
  obtain ⟨k', hk', e1', e2', e3'⟩ := find hc'
  rw [e2, e2', ← e3, ← e3']
  have hkk : k ≠ k' := fun h ↦ by
    subst h
    exact hne ((List.idxOf_inj hc).mp (e1.symm.trans e1'))
  rcases Nat.lt_or_gt_of_ne hkk with h | h
  · have h1 := prefixSum_mono (2 ^ ((blockColsOf ks).map (ks.getD · 0)).getD · 0) order (show k + 1 ≤ k' by omega)
    rw [prefixSum_succ _ order k hk] at h1
    exact .inl h1
  · have h1 := prefixSum_mono (2 ^ ((blockColsOf ks).map (ks.getD · 0)).getD · 0) order (show k' + 1 ≤ k by omega)
    rw [prefixSum_succ _ order k' hk'] at h1
    exact .inr h1

/-- Where a table's committed column is: in a block of its own, or in a slot of `q_keccak`. -/
theorem placed_home {L : Layout} (hL : L.placements = (placementsOf (kappasOf L)).1) {c : Nat} {p : Placement} (h : L.placements.getD c none = some p) :
    (c ∈ blockColsOf (kappasOf L) ∧ p.index = offOf (kappasOf L) c ∧ p.variableCount = (kappasOf L).getD c 0) ∨
      ∃ s < 64, keccakSlot c = some s ∧ p.index = offOf (kappasOf L) qkeccak + s * 2 ^ p.variableCount ∧ 2 ^ (kappasOf L).getD qkeccak 0 = 64 * 2 ^ p.variableCount := by
  rw [hL, placementsOf_getD] at h
  split at h
  swap
  · cases h
  rename_i hc
  have hc210 : c < 210 := by rwa [columnKappas_length] at hc
  unfold placementOf at h
  split at h
  · rename_i s hs
    obtain rfl := Option.some.inj h
    have hs' := hs
    rw [keccakSlot_eq] at hs'
    have hk : 73 ≤ c ∧ s < 64 := by
      split_ifs at hs' with h1 h2
      · have := Option.some.inj hs'; omega
      · have := Option.some.inj hs'; omega
    refine .inr ⟨s, hk.2, hs, rfl, ?_⟩
    have e1 : (kappasOf L).getD c 0 = L.tableLogHeights.getD 5 0 := by rw [kappasOf_getD L hc210]; exact kappaAt_keccak _ hk.1 hc210
    have e2 : (kappasOf L).getD qkeccak 0 = L.tableLogHeights.getD 5 0 + 6 := by rw [kappasOf_getD L (by decide)]; rfl
    simp only [e1, e2, Nat.pow_add]
    omega
  · rename_i hs
    split at h
    · cases h
    · rename_i hv
      obtain rfl := Option.some.inj h
      exact .inl ⟨(mem_blockColsOf _).mpr ⟨hc, hs, hv⟩, rfl, rfl⟩

/-- **Two committed columns of the tables** have disjoint places in the stack. -/
theorem placed_apart {L : Layout} (hL : L.placements = (placementsOf (kappasOf L)).1) {c c' : Nat} (h6 : 6 ≤ c) (h6' : 6 ≤ c') (hne : c ≠ c') {p p' : Placement} (h : L.placements.getD c none = some p) (h' : L.placements.getD c' none = some p') :
    p.index + 2 ^ p.variableCount ≤ p'.index ∨ p'.index + 2 ^ p'.variableCount ≤ p.index := by
  have hq : qkeccak ∈ blockColsOf (kappasOf L) := qkeccak_mem_blockColsOf _ _ _
  have q5 : qkeccak = 5 := rfl
  have inq : ∀ {s v o K : Nat}, s < 64 → K = 64 * 2 ^ v → o ≤ o + s * 2 ^ v ∧ o + s * 2 ^ v + 2 ^ v ≤ o + K := fun {s v o K} hs hK ↦ by
    have := Nat.mul_le_mul_right (2 ^ v) (show s + 1 ≤ 64 by omega)
    rw [Nat.succ_mul] at this
    omega
  rcases placed_home hL h with ⟨m1, e1, e2⟩ | ⟨s, hs, ks, e1, e2⟩ <;> rcases placed_home hL h' with ⟨m1', e1', e2'⟩ | ⟨s', hs', ks', e1', e2'⟩
  · rw [e1, e1', e2, e2']
    exact blocks_apart m1 m1' hne
  · have h1 := blocks_apart m1 hq (by omega)
    obtain ⟨h2, h3⟩ := inq (o := offOf (kappasOf L) qkeccak) hs' e2'
    rw [e1, e1', e2]
    omega
  · have h1 := blocks_apart hq m1' (by omega)
    obtain ⟨h2, h3⟩ := inq (o := offOf (kappasOf L) qkeccak) hs e2
    rw [e1, e1', e2']
    omega
  · have hss : s ≠ s' := fun e ↦ hne (by
      subst e
      rw [keccakSlot_eq] at ks ks'
      split_ifs at ks ks' <;> have := Option.some.inj ks <;> have := Option.some.inj ks' <;> omega)
    have hv : 2 ^ p.variableCount = 2 ^ p'.variableCount := by omega
    rw [e1, e1', hv]
    rcases Nat.lt_or_gt_of_ne hss with h | h
    · have := Nat.mul_le_mul_right (2 ^ p'.variableCount) (show s + 1 ≤ s' by omega)
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right (2 ^ p'.variableCount) (show s' + 1 ≤ s by omega)
      rw [Nat.succ_mul] at this
      omega

/-- **A committed column of the tables** lies in the layout's whole lanes. -/
theorem placed_in {L : Layout} (hL : L.placements = (placementsOf (kappasOf L)).1) (hlog : L.stackLog = (placementsOf (kappasOf L)).2.1) (hl : L.stackLanes = (placementsOf (kappasOf L)).2.2) {c : Nat} {p : Placement}
    (h : L.placements.getD c none = some p) : p.index + 2 ^ p.variableCount ≤ L.stackLanes * 2 ^ (L.stackLog - 6) := by
  have h6' : 6 ≤ L.stackLog := by rw [hlog, placementsOf_eq]; exact (Nat.le_max_left _ _).trans' (by decide)
  have ht := (committed_bounds _ _ h6' (placedTotal_le _ L hlog)).1
  have hl' : L.stackLanes = committedLanes (placedTotal (kappasOf L)) L.stackLog := by rw [hl, placementsOf_eq, hlog, placementsOf_eq]
  rw [← hl', Nat.shiftLeft_eq] at ht
  refine Nat.le_trans ?_ ht
  have tile := (blocks_tile (ks := kappasOf L)).1
  rcases placed_home hL h with ⟨m1, e1, e2⟩ | ⟨s, hs, -, e1, e2⟩
  · rw [e1, e2]
    exact tile c m1
  · have h1 := tile qkeccak (qkeccak_mem_blockColsOf _ _ _)
    have h2 := Nat.mul_le_mul_right (2 ^ p.variableCount) (show s + 1 ≤ 64 by omega)
    rw [Nat.succ_mul] at h2
    rw [e2] at h1
    rw [e1]
    omega

theorem placed_kappa {L : Layout} (hL : L.placements = (placementsOf (kappasOf L)).1) {c : Nat} {p : Placement} (h : L.placements.getD c none = some p) : c < 210 ∧ p.variableCount = (kappasOf L).getD c 0 := by
  rw [hL, placementsOf_getD] at h
  split at h
  swap
  · cases h
  rename_i hc
  refine ⟨by rwa [columnKappas_length] at hc, ?_⟩
  unfold placementOf at h
  split at h
  · obtain rfl := Option.some.inj h
    rfl
  · split at h
    · cases h
    · obtain rfl := Option.some.inj h
      rfl

/-- **A placed column of a witness** has the size of its placement, and lies in the layout's whole lanes. -/
theorem honest_placed {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog} {W : Witness} (hW : witness? prog input e = some W) {c : Nat} {p : Placement} (h : W.layout.placements.getD c none = some p) :
    (W.cols.getD c #[]).size = 2 ^ p.variableCount ∧ p.index + 2 ^ p.variableCount ≤ W.layout.stackLanes * 2 ^ (W.layout.stackLog - 6) := by
  unfold witness? at hW
  split_ifs at hW
  rcases hrs : runSteps (Extraction.powIndex e.logMemorySize) (Extraction.powIndex prog.logSize) prog e with _ | steps
  · simp [hrs] at hW
  simp only [hrs] at hW
  split_ifs at hW
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hW
  obtain ⟨h1, -, -, -, h5, h6, h7⟩ := buildLayout_some hL
  obtain ⟨hmem, hbc⟩ := rowsOf_sizes (Extraction.powIndex e.logMemorySize) e.memory prog.logSize steps
  obtain ⟨hc, hv⟩ := placed_kappa h5 h
  refine ⟨?_, placed_in h5 h6 h7 h⟩
  have := size_colsOf e.memory (rowsOf (Extraction.powIndex e.logMemorySize) e.memory prog.logSize steps) L.tableLogHeights hmem hbc hc
  rw [ProverAsm.Model.OrchA.buildWitness_cols, hv, kappasOf_getD L hc, h1, logBytecode_eq hL]
  exact this

/-- The stack is not empty. -/
theorem stack_pos {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog} {W : Witness} (hW : witness? prog input e = some W) : 6 ≤ W.layout.stackLog ∧ 0 < W.layout.stackLanes * 2 ^ (W.layout.stackLog - 6) := by
  obtain ⟨-, -, -, -, -, hlog, hl⟩ := buildLayout_some (ProverAsm.Model.Orch.witness_buildLayout hW)
  have h6' : 6 ≤ W.layout.stackLog := by rw [hlog, placementsOf_eq]; exact (Nat.le_max_left _ _).trans' (by decide)
  have ht := (committed_bounds _ _ h6' (placedTotal_le _ W.layout hlog)).1
  have hl' : W.layout.stackLanes = committedLanes (placedTotal (kappasOf W.layout)) W.layout.stackLog := by rw [hl, placementsOf_eq, hlog, placementsOf_eq]
  rw [← hl', Nat.shiftLeft_eq] at ht
  have h1 := (blocks_tile (ks := kappasOf W.layout)).1 qkeccak (qkeccak_mem_blockColsOf _ _ _)
  have h2 := Nat.two_pow_pos ((kappasOf W.layout).getD qkeccak 0)
  exact ⟨h6', by omega⟩

end

#guard_axioms proof_short
#guard_axioms input_prods_pos
#guard_axioms placed_apart
#guard_axioms honest_placed

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
