module

public import ProverAsm.Bus.X64.Products.Frame
import ProverAsm.Runtime.X64.NullFrom
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Contract.Bus.Equiv
import ProverAsm.Heavy

/-!
# The rows on `gkr::prove_products_with` from its parts

The function's parts (`Frame.Parts`) give its two rows: the head of the loop over the rounds, for each step of two levels and each round of it (`roundLoopHead_of_parts`), and the return
(`productsReturn_of_parts`). A refused allocation of a part is one of the whole call, because the call's run reaches the part's start.
-/

namespace ProverAsm.Bus.X64.Products.Frame

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

@[expose] public section

/-- **The parts hold for each call that the rows speak of**, with at least one level. -/
def PartsHold [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  BusCalls rt S0 Sw tb cell offS → ∀ k, Placed productsCode k → ∀ S σ T pool wp sc g m0, busStack S0 ≤ S + 2464 → rt.budget = S0 → sc.off = offS → 0 < g.D → ProductsCall rt S σ T pool wp tb cell sc g m0 →
    Parts rt k S σ T pool wp tb cell sc g m0

end

section

variable [Host] {k : Nat} {s0 : MachineState}

/-- **A part after a run**: from `s0` to a border and from there to the next. -/
public theorem part_after {a : Nat} {P : MachineData → Prop} {R Q : MachineState → Prop} (h : Eventually (step1 Host.exe) (fun st ↦ R st ∨ ProductsRefused k s0 st) s0)
    (hR : ∀ st, R st → At k a P st) (hp : Part k a P Q) : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) s0 := by
  refine Eventually.bind (eventually_reaches h) fun st ⟨h1, h2⟩ ↦ ?_
  rcases h1 with h1 | h1
  · obtain ⟨d, pc⟩ := st
    obtain ⟨rfl, h3⟩ := hR _ h1
    exact (hp d h3).mono fun _ ↦ Or.imp_right fun h ↦ h.up h2 (fun _ ↦ id) (fun _ ↦ id) (fun _ ↦ id)
  · exact .done _ (.inr h1)

variable {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData}

/-- The run comes to `Q` or to a refused allocation. -/
local notation "Comes" Q:max => Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) s0

/-- The head of the first step. -/
theorem comes_first (h : Parts rt k S σ T pool wp tb cell sc g m0) (h0 : s0 = ⟨m0, Host.addrOf (k + 0)⟩) : Comes (At k 1457 (Step rt S σ T pool wp tb cell sc g m0 0)) := by
  subst h0
  have b0 := h.entry m0 rfl
  have b1 := part_after b0 (fun _ h ↦ h) (h.build 0 (by decide))
  have b2 := part_after b1 (fun _ h ↦ h) (h.build 1 (by decide))
  have b3 := part_after b2 (fun _ h ↦ h) (h.build 2 (by decide))
  exact part_after b3 (fun _ h ↦ h) h.root

/-- A step of two levels that has rounds: each round's head, from the step's. -/
theorem comes_round (h : Parts rt k S σ T pool wp tb cell sc g m0) {j : Nat} (h2 : leftAt g.D j % 2 = 0) (hj : Comes (At k 1457 (Step rt S σ T pool wp tb cell sc g m0 j))) :
    ∀ r, r < g.D - leftAt g.D j → Comes (At k 5159 (Round rt S σ T pool wp tb cell sc g m0 j r))
  | 0, hr => part_after hj (fun _ h ↦ h) (h.two j h2) |>.mono fun _ h ↦ h.imp_left fun h ↦ by rwa [ite_eq_right (by omega)] at h
  | r + 1, hr => part_after (comes_round h h2 hj r (by omega)) (fun _ h ↦ h) (h.round j r) |>.mono fun _ h ↦ h.imp_left fun h ↦ by rwa [ite_eq_right (by omega)] at h

/-- The children of a step of two levels. -/
theorem comes_child (h : Parts rt k S σ T pool wp tb cell sc g m0) {j : Nat} (h2 : leftAt g.D j % 2 = 0) (hle : leftAt g.D j ≤ g.D) (hj : Comes (At k 1457 (Step rt S σ T pool wp tb cell sc g m0 j))) :
    Comes (At k 2689 (Child rt S σ T pool wp tb cell sc g m0 j)) := by
  by_cases hD : leftAt g.D j = g.D
  · exact part_after hj (fun _ h ↦ h) (h.two j h2) |>.mono fun _ h ↦ h.imp_left fun h ↦ by rwa [ite_eq_left hD] at h
  · obtain ⟨r, hr⟩ : ∃ r, r + 1 = g.D - leftAt g.D j := ⟨g.D - leftAt g.D j - 1, by omega⟩
    exact part_after (comes_round h h2 hj r (by omega)) (fun _ h ↦ h) (h.round j r) |>.mono fun _ h ↦ h.imp_left fun h ↦ by rwa [ite_eq_left hr] at h

omit [Host] in
theorem leftAt_le (D : Nat) : ∀ j, leftAt D j ≤ D
  | 0 => le_rfl
  | j + 1 => (Nat.sub_le _ _).trans (leftAt_le D j)

/-- **A step from its head**: the next step's head, or the walk's end where no level is left. -/
theorem comes_next (h : Parts rt k S σ T pool wp tb cell sc g m0) {j : Nat} (hj : Comes (At k 1457 (Step rt S σ T pool wp tb cell sc g m0 j))) :
    Comes (fun st ↦ if leftAt g.D (j + 1) = 0 then At k 1358 (Done rt S σ T pool wp tb cell sc g m0) st else At k 1457 (Step rt S σ T pool wp tb cell sc g m0 (j + 1)) st) := by
  rcases Nat.mod_two_eq_zero_or_one (leftAt g.D j) with h2 | h2
  · refine part_after (comes_child h h2 (leftAt_le _ _) hj) (fun _ h ↦ h) (h.children j) |>.mono fun _ h ↦ h.imp_left fun h ↦ ?_
    by_cases h0 : leftAt g.D j = 2
    · rw [ite_eq_left h0] at h; rwa [ite_eq_left (by rw [leftAt, stepHeight, h0]; rfl)]
    · rw [ite_eq_right h0] at h
      by_cases hz : leftAt g.D j = 0
      · obtain ⟨-, _, _, _, _, _, _, _, hh⟩ := h
        exact absurd (by rw [leftAt, hz, Nat.zero_sub]) hh.more
      · rwa [ite_eq_right (by rw [leftAt, stepHeight, ite_eq_right (by omega)]; omega)]
  · refine part_after hj (fun _ h ↦ h) (h.one j h2) |>.mono fun _ h ↦ h.imp_left fun h ↦ ?_
    by_cases h0 : leftAt g.D j = 1
    · rw [ite_eq_left h0] at h; rwa [ite_eq_left (by rw [leftAt, stepHeight, h0]; rfl)]
    · rw [ite_eq_right h0] at h; rwa [ite_eq_right (by rw [leftAt, stepHeight, ite_eq_left h2]; omega)]

/-- **Each step's head**, as long as a level is left. -/
theorem comes_step (h : Parts rt k S σ T pool wp tb cell sc g m0) (h0 : s0 = ⟨m0, Host.addrOf (k + 0)⟩) : ∀ j, leftAt g.D j ≠ 0 → Comes (At k 1457 (Step rt S σ T pool wp tb cell sc g m0 j))
  | 0, _ => comes_first h h0
  | j + 1, hj => comes_next h (comes_step h h0 j fun hz ↦ hj (by rw [leftAt, hz, Nat.zero_sub])) |>.mono fun _ h ↦ h.imp_left fun h ↦ by beta_reduce at h; rwa [ite_eq_right hj] at h

/-- The end of the walk. -/
theorem comes_done (h : Parts rt k S σ T pool wp tb cell sc g m0) (h0 : s0 = ⟨m0, Host.addrOf (k + 0)⟩) (hD : 0 < g.D) : Comes (At k 1358 (Done rt S σ T pool wp tb cell sc g m0)) := by
  obtain ⟨j, hj⟩ : ∃ j, j + 1 = (g.D + 1) / 2 := ⟨(g.D + 1) / 2 - 1, by omega⟩
  exact comes_next h (comes_step h h0 j fun hz ↦ absurd ((leftAt_eq_zero _).1 hz) (by omega)) |>.mono fun _ h ↦ h.imp_left fun h ↦ by beta_reduce at h; rwa [ite_eq_left ((leftAt_eq_zero _).2 (by omega))] at h

end

section

/-! ## A layer at a head is the row's -/

theorem held_of {own : List (BitVec 64 × Nat)} {p : BitVec 64} {c n : Nat} {z : Nat} (h : ∀ b ∈ (Buf.mk p c).block z, b ∈ own) (hn : n ≤ z * c) : Held own p n := by
  by_cases hc : c = 0
  · subst hc; exact .inl (by omega)
  · exact .inr ⟨(p, z * c), h _ (by simp [Buf.block, hc]), rfl, hn⟩

theorem held_of_filter {own : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat} {l : List (BitVec 64 × Nat)} (h : ∀ b ∈ l.filter (0 < ·.2), b ∈ own) (hm : (p, n) ∈ l) : Held own p n := by
  by_cases hc : n = 0
  · exact .inl hc
  · exact .inr ⟨(p, n), h _ (List.mem_filter.2 ⟨hm, by simpa using Nat.pos_of_ne_zero hc⟩), rfl, le_rfl⟩

/-- **A tree's state at a head holds its layer**, as the row says it. -/
theorem TreeStateAt.held {d : DataMem} {p : BitVec 64} {b : TreeBufs} {st : Layer} {t : Array E} {i : Nat} (h : TreeStateAt d p b st t i) {own : List (BitVec 64 × Nat)}
    (ho : ∀ x ∈ b.blocks, x ∈ own) : LayerHeld own d p t := by
  have hb : ∀ x ∈ b.toLayerBufs.blocks, x ∈ own := fun x hx ↦ ho x (List.mem_append_left _ hx)
  have e (i j : Nat) : off (off p i) j = off p (i + j) := by simp only [off, BitVec.add_assoc, BitVec.ofNat_add]
  have hl := h.layer
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h.bufs
  obtain ⟨l1, l2, ⟨q, hq, l3⟩, ⟨r, hr, l4⟩, l5⟩ := hl
  refine ⟨b.vp, b.vcap, st, h.layer, h.ok.rep, h.ok.sorted, h.nones, h.ok.table, held_of_filter hb (by simp), ⟨b.gp, b.gcap, ?_, b3, held_of_filter hb (by simp)⟩, ?_,
    r, b.ocap, hr, h.onesCap.1, ?_⟩
  · obtain ⟨c, hc⟩ := hq
    exact ⟨b.gcap, b3, by rw [e]; exact b4, hc.2.2.1, h.groups.1, by have := h.groups.2.1; omega, h.groups.2.2.1, by have := h.groups.2.2.2; omega⟩
  · obtain ⟨n, n1, n2, n3, n4, n5⟩ := h.spare
    exact ⟨b.sp, b.scap, n, ⟨b.scap, b5, by rw [e]; exact b6, by rw [e]; exact n1, n2, by omega, n4, by omega⟩, b5, n2, held_of_filter hb (by simp)⟩
  · obtain ⟨c, hc⟩ := hr
    have : r = b.op := BitVec.eq_of_toNat_eq (ProverAsm.Contract.Layout.usize_unique hc.2.1 (by rw [e]; exact b7))
    subst this
    exact held_of (z := 16) (fun x hx ↦ ho x (List.mem_append_right _ hx)) le_rfl

end

public section

variable [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {offS : Nat}

/-- **The rounds of each layer of four children, from the function's parts.** -/
theorem roundLoopHead_of_parts (h : PartsHold rt S0 Sw tb cell offS) : RoundLoopHead rt S0 Sw tb cell offS := by
  rintro j r hB k hk S σ T pool wp sc g m0 hS hb ho ⟨h1, h2, h3⟩ hc
  have hp := h hB k hk S σ T pool wp sc g m0 hS hb ho (by have := leftAt_le g.D j; omega) hc
  have he : Kraken.label! proveProductsLabel = Host.addrOf (k + 0) := hk.label (j := 0) (by rfl)
  refine (comes_round hp h2 (comes_step hp (by rw [he]) j (by omega)) r h3).mono fun st ↦ Or.imp_left ?_
  rintro ⟨hpc, x, sp, bytes, σ', lines, B, P, R, L, ls, hh⟩
  have hw := hh.step.walking
  have hL : ∀ t : Fin 3, ∀ b ∈ (L t).blocks, b ∈ B.blocks g ++ (P.block 24 ++ R.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks) := fun t b hb ↦
    List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, List.mem_finRange t, hb⟩))
  refine ⟨hpc, hh.rbx, σ', lines, _, x, sp, bytes, hw.kept, hh.step.state, ⟨hw.transcript.1, B.proof, hw.transcript.2, fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)⟩,
    ⟨R.ptr, ⟨?_, hh.step.rs.2.2.1⟩, ?_⟩, (hh.step.trees 0).held (hL 0), (hh.step.trees 1).held (hL 1), (hh.step.trees 2).held (hL 2)⟩
  · have hR := hh.step.rs.2.1
    rw [hh.step.rs.1]
    exact ⟨R.cap, hR.cap, hR.ptr, hR.len, hR.le, hR.small, hR.ne, hR.aligned⟩
  · have hR := hh.step.rs.2.1.le
    rw [hh.step.rs.1]
    exact held_of (z := 24) (c := R.cap) (fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hb))) (by omega)

/-- **The whole run, from the function's parts.** -/
theorem productsReturn_of_parts (h : PartsHold rt S0 Sw tb cell offS) : ProductsReturn rt S0 Sw tb cell offS := by
  intro hB k hk S σ T pool wp sc g m0 hS hb ho hD hc
  have hp := h hB k hk S σ T pool wp sc g m0 hS hb ho hD hc
  have he : Kraken.label! proveProductsLabel = Host.addrOf (k + 0) := hk.label (j := 0) (by rfl)
  exact part_after (comes_done hp (by rw [he]) hD) (fun _ h ↦ h) hp.done

end

#guard_axioms roundLoopHead_of_parts
#guard_axioms productsReturn_of_parts

end ProverAsm.Bus.X64.Products.Frame
