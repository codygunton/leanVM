module

public import ProverX64V3Clmul.Runtime.RealRun.WhirClaim
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit

/-!
# The jobs of `fold_lsb` and `glue` on a record: a claim's entry

The premises that `FoldLsbRun` and `GlueRun` (`Whir/Chunks/Contract.lean`) have for a claim, at the first arrival at each trampoline. The lemmas are in `WhirClaimOf.lean`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks

@[expose] public section

/-- The job's ghosts, as text. -/
def chunkText [Kraken.Labels] (J : ChunkJob) (s : Stop) : String :=
  let c := claimOf s
  s!"T = {s.threadCount}, claim {c.start}..{c.stop} of worker {c.worker}; n {J.n}, w {J.w}, base {J.base.toNat}, rsp {(s.reg .rsp).toNat}"

/-- A check at the claim's entry, by its parts. -/
def atChunk (id key : String) (job : (h : Host) → Stop → ChunkJob) (parts : Host → Stop → Parts) : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      let s := s.byWorker
      match (parts h s).filter (!·.2 ()) with
      | [] => (.holds, chunkText (job h s) s)
      | bad => (.fails (", ".intercalate (bad.map (·.1))), chunkText (job h s) s) }

/-- The claim's entry of a job of the family. -/
def chunkRow (id thm : String) (traces : List String) (F : List Directive) (S : Nat) (job : (h : Host) → Stop → ChunkJob) (rd : (h : Host) → Stop → List (BitVec 64 × Nat)) (src : (h : Host) → Stop → Parts) : Row where
  id := "test:" ++ id
  thm := thm
  traces := traces
  stops := [{ id, sym := some (symOf F), directive := some 0 }]
  premises := [
    placedPremise "Placed" F, codeAt (symOf F) id,
    atChunk id "ClaimPre" job fun h s ↦ letI : Host := h; chunkClaimParts (job h s) (rd h s) S s,
    atChunk id "+ the pool's job" job fun h s ↦ letI : Host := h; poolJobParts (job h s) (Kraken.label! (symOf F)) s,
    atChunk id "ChunkInv" job fun h s ↦ chunkParts (job h s) (rd h s) s,
    atChunk id "ChunkInv.src" job src]

/-- `FoldLsbRun`. -/
def wj65 : Row := chunkRow "wj65" "ProverX64V3Clmul.Whir.Chunks.FoldLsbRun" ["recursion"] ProverX64V3Clmul.Whir.Closure0Closure0Closure0.code 760
  (fun h s ↦ letI : Host := h; foldLsbOf s) (fun h s ↦ letI : Host := h; foldLsbRd s) fun h s ↦ letI : Host := h; foldLsbParts s

/-- `GlueRun`. -/
def wj62 : Row := chunkRow "wj62" "ProverX64V3Clmul.Whir.Chunks.GlueRun" ["keccak", "recursion"] ProverX64V3Clmul.Whir.WhirGlueClosure0.code 904
  (fun h s ↦ letI : Host := h; glueOf s) (fun h s ↦ letI : Host := h; glueRd s) fun h s ↦ letI : Host := h; glueParts s

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
