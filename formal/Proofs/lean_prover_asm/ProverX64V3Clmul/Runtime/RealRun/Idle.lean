module

public import ProverX64V3Clmul.Runtime.RealRun.Pool
public import ProverX64V3Clmul.Runtime.RealRun.Rseq

/-!
# What an idle pool writes between two dispatches

A text on one thread's steps is about a view of the run in which the other threads' late writes happen at the next dispatch. A record has them where they happened. `idleBytes` is the thread model's set of them
(`IdleBytes`, `Runtime/Threads/Design/X64.lean`) for the workers alone, not thread 0: the pool's generation and `entry`, the workers' array, and each worker's thread record, stack and thread-local storage (which glibc puts into the mapping of its
stack). `IdleOf.lean` has the lemma: each of these bytes is one of `IdleBytes` for the layout read from the stop. It is the one set that a check may leave out for them (`Stop.offIdle`), and the answer is then no `holds`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- `IdleBytes` at the layout of the stop: address and length. The arriving thread is thread 0. -/
def idleBytes [Kraken.Labels] (s : Stop) : List (Nat × Nat) :=
  if 2 ≤ s.threadCount then
    [(s.pool.toNat, 8), (s.pool.toNat + poolEntry, 8), (s.workers.toNat, workerBytes * s.threadCount)] ++
      ((List.range s.threadCount).filter (0 < ·)).flatMap fun i ↦ [((s.threadRec i).toNat, threadBytes), ((s.threads[i]?.map (·.stackLo)).getD 0, (s.threads[i]?.map fun t ↦ t.stackHi - t.stackLo).getD 0)]
  else []

def inIdle (rs : List (Nat × Nat)) (p : Nat) : Bool := rs.any fun r ↦ decide (r.1 ≤ p) && decide (p < r.1 + r.2)

/-- The region `g`, its bytes in `l` as in `rs`. -/
def Region.keepIn (rs : List Region) (l : List (Nat × Nat)) (g : Region) : Region :=
  if l.any (fun r ↦ decide (g.base < r.1 + r.2) && decide (r.1 < g.base + g.size)) then
    { base := g.base, size := g.size, perms := g.perms, name := g.name
      get := fun i ↦ if inIdle l (g.base + i) then (byteAt rs (g.base + i)).getD (g.get i) else g.get i }
  else g

/-- **The view**: the stop `s` with the bytes of the idle set as at the earlier stop `s1`. -/
def Stop.keepIdle [Kraken.Labels] (s s1 : Stop) : Stop :=
  let rs := s1.dataRegions; let l := idleBytes s1
  { s with regions := s.regions.map (Region.keepIn rs l) }

/-- The mark for the kernel's writes, and the one for the idle pool's. -/
def maskedMark : String := "holds of the masked state: the threads' rseq bytes as before, which the kernel has changed; the recorded state fails"
def viewMark : String := "holds of the view: the bytes that an idle pool writes between two dispatches as before (IdleBytes, idleBytes); the recorded state fails"

/-- The answer of a check on the recorded state; if it is no, on the state without the kernel's writes, then without the idle pool's too: `f` has the later stops changed by the function it gets. -/
def offIdle (f : (Stop → Stop → Stop) → Verdict × String) : (Host → Verdict × String) := fun h ↦ letI : Host := h
  match f fun s _ ↦ s with
  | (.fails v, g) => match f Stop.keepRseq with
    | (.holds, g') => (.notChecked maskedMark, g')
    | _ => match f fun s s1 ↦ (s.keepRseq s1).keepIdle s1 with
      | (.holds, g') => (.notChecked viewMark, g')
      | (.fails v', g') => (.fails v', g')
      | _ => (.fails v, g)
  | r => r

end

end ProverX64V3Clmul.Runtime.RealRun
