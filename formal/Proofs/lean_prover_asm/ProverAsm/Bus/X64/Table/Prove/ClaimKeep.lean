module

public import ProverAsm.Bus.X64.Table.Prove.Sizes
public import ProverAsm.Bus.X64.Table.Prove.Step
import ProverAsm.Model.Gkr.Products.Rounds
import ProverAsm.Heavy

/-!
# The claims of the tables, across a step

- `claims_keep`, `claims_snoc`: the claims built so far stay, and one more.
- `copy_es`, `es_take`: elements that `memcpy` copied, and the first of them.
- `claimBlocks_snoc`: the blocks of one claim more.
- `sentAt_driver`: a run to a place of the claims has a run to the driver after the rounds. `Entry.tau_le`: each table's height is at most the point's length.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Model.Table ProverAsm.Bus.X64.BodyKit
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

public section

section
variable {d d' : DataMem} {p a res : BitVec 64} {xs : List E} {dr : Driver} {cb : List ClaimBufs}

theorem es_take (h : Statement.Bus.EsAt d a xs) (n : Nat) : Statement.Bus.EsAt d a (xs.take n) := by
  have hl : (xs.take n).length ≤ xs.length := List.length_take_le' n xs
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have := h.1
    unfold NoWrap at this ⊢
    omega
  · have e : xs.flatMap E.toBytes = (xs.take n).flatMap E.toBytes ++ (xs.drop n).flatMap E.toBytes := by rw [← List.flatMap_append, List.take_append_drop]
    have hi' : i < (xs.flatMap E.toBytes).length := by rw [e, List.length_append]; omega
    rw [h.2 i hi']
    simp only [e, List.getElem_append_left hi]

/-- **Elements that were copied.** -/
theorem copy_es (h : Statement.Bus.EsAt d a xs) (hp : NoWrap p (24 * xs.length)) (hb : BytesAt d' p (NativeRustcX64.bytesOf d a (24 * xs.length))) : Statement.Bus.EsAt d' p xs := by
  refine ⟨hp, fun i hi ↦ ?_⟩
  have hi' : i < 24 * xs.length := by rwa [es_len] at hi
  rw [hb i (by simpa [NativeRustcX64.bytesOf] using hi')]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, h.2 i hi, Option.getD_some]

theorem claimBlocks_snoc (b : ClaimBufs) : claimBlocks res (cb ++ [b]) = claimBlocks res cb ++ [(b.1.1, 24 * b.1.2), (b.2.1, 24 * b.2.2)].filter fun r ↦ 0 < r.2 := by
  simp only [claimBlocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append, List.cons_append]

/-- **The claims stay**, with their records and their buffers. -/
theorem claims_keep (h : ClaimsTo d res dr cb) (h1 : ∀ j < cb.length, Same d d' (off res (claimsBytes * j)) claimsBytes)
    (h2 : ∀ b ∈ (cb.flatMap fun b : ClaimBufs ↦ [(b.1.1, 24 * b.1.2), (b.2.1, 24 * b.2.2)]).filter fun r ↦ 0 < r.2, Same d d' b.1 b.2) : ClaimsTo d' res dr cb := fun j hj ↦ by
  obtain ⟨a1, a2, a3, a4⟩ := h j hj
  have s1 := same_filter h2 (b := (cb[j].1.1, 24 * cb[j].1.2)) (List.mem_flatMap.mpr ⟨cb[j], List.getElem_mem hj, .head _⟩)
  have s2 := same_filter h2 (b := (cb[j].2.1, 24 * cb[j].2.2)) (List.mem_flatMap.mpr ⟨cb[j], List.getElem_mem hj, .tail _ (.head _)⟩)
  have s3 := (h1 j hj).part 24 24 (by decide)
  rw [off_off] at s3
  have l1 := a1.le
  have l2 := a3.le
  refine ⟨a1.keep ((h1 j hj).head (by decide)), es_keep a2 (s1.head ?_), a3.keep s3, es_keep a4 (s2.head (Nat.mul_le_mul_left _ l2))⟩
  rw [List.length_take]
  exact Nat.mul_le_mul_left _ l1

/-- **One claim more.** -/
theorem claims_snoc {b : ClaimBufs} (h : ClaimsTo d res dr cb) (h1 : BufAt d (off res (claimsBytes * cb.length)) b.1 (min (dr.tables.getD cb.length default).tau dr.chi.length))
    (h2 : Statement.Bus.EsAt d b.1.1 (dr.chi.take (dr.tables.getD cb.length default).tau)) (h3 : BufAt d (off res (claimsBytes * cb.length + 24)) b.2 (evalsAt dr cb.length).length)
    (h4 : Statement.Bus.EsAt d b.2.1 (evalsAt dr cb.length)) : ClaimsTo d res dr (cb ++ [b]) := fun j hj ↦ by
  rcases Nat.lt_or_ge j cb.length with hl | hl
  · rw [List.getElem_append_left hl]
    exact h j hl
  · obtain rfl : j = cb.length := by rw [List.length_append, List.length_singleton] at hj; omega
    rw [List.getElem_concat_length rfl]
    exact ⟨h1, h2, h3, h4⟩

end

/-- A run to a place of the claims has a run to the driver after the rounds. -/
theorem sentAt_driver {a : TableArgs} {i j : Nat} {sp sp' : Sponge} {d : Driver} {bytes : List UInt8} (h : transcriptRun (sentAt a i j) sp = some (d, sp', bytes)) :
    ∃ sp1 b1, transcriptRun (driverAt a a.n) sp = some (d, sp1, b1) := by
  rw [sentAt, transcriptRun_bind] at h
  rcases hd : transcriptRun (driverAt a a.n) sp with _ | ⟨d', sp1, b1⟩
  · rw [hd] at h; cases h
  refine ⟨sp1, b1, ?_⟩
  rw [hd, Option.bind_some, transcriptRun_bind] at h
  cases h1 : transcriptRun (Script.sendList ((d'.tables.take i).flatMap (evalsOf d'.chi) ++ (evalsOf d'.chi (d'.tables.getD i default)).take j)) sp1 with
  | none => rw [h1] at h; cases h
  | some x =>
    rw [h1] at h
    simp only [transcriptRun, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]

/-- **A table's height is at most the point's length.** -/
theorem Entry.tau_le [Kraken.Labels] {c : TCall} (he : Entry c) {i : Nat} (hi : i < 6) {sp' : Sponge} {d : Driver} {bytes : List UInt8}
    (h : transcriptRun (driverAt c.a c.a.n) c.a.ps.sponge = some (d, sp', bytes)) : (d.tables.getD i default).tau ≤ c.a.n := by
  obtain ⟨st, hR⟩ := he.rel le_rfl h
  have h6 := he.pre.2.2.2.2.2.1
  rw [(hR.table i hi).tau]
  show (c.a.ts.map (·.tau)).getD i 0 ≤ _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  exact ProverAsm.Bus.X64.Table.Prove.tau_le (List.getElem_mem _)

end

#guard_axioms claims_keep
#guard_axioms Entry.tau_le

end ProverAsm.Bus.X64.Table.Prove
