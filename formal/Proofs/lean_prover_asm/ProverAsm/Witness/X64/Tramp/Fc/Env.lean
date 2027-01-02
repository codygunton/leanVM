module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverAsm.Witness.X64.Tramp.Fc.Facts
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.DispatchRt

/-!
# `from_committed`'s job

The job (`FcEnv`): the environment's words (`FcEnv.ws`), the committed column, the extent. Its invariant (`FcEnv.Inv`) is `SiteInv` of
the words, the regions the trampoline reads (`FcEnv.rs`: the committed column, the constants) and the extent, with the constants at their
labels, as `run`'s job has it. `FcEnv.Ok` is what does not depend on memory. `FcEnv.Claims`: the trampoline's claims, the interface of the
trampoline's proof (`Tramp/Fc/Job.lean`) for `from_committed`.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (Table tableAddr TablesIn InTables)

@[expose] public section

/-- **`from_committed`'s job**: the environment's words, the committed column, the extent. -/
structure FcEnv where
  data : BitVec 64
  c : BitVec 64
  np : BitVec 64
  dp : BitVec 64
  sl : BitVec 64
  cm : BitVec 64
  len : Nat
  n : Nat
  depth : Nat
  ext : BitVec 64
  written : Nat
  cap : BitVec 64
  arr : BitVec 64

namespace FcEnv

variable (e : FcEnv)

/-- The environment's words. -/
def ws : List (BitVec 64 × Nat) :=
  fromCommittedWords e.data e.c e.np e.dp e.sl e.cm e.len e.n e.depth e.ext e.written e.cap e.arr

/-- The extent's bytes. -/
def extSize : Nat := 8 * (25 * (12800 * e.written))

section
variable [Host]

/-- The regions the trampoline reads: the committed column, the constants. -/
def rs : List (BitVec 64 × Nat) :=
  [(e.cm, 200 * e.n)] ++ fcRdTables.map fun t ↦ (tableAddr t, t.2.1.length)

end

/-- The buffer it writes: the extent. -/
def bufs : List Buf := [extBuf e.ext e.written]

section
variable [Host]

/-- **The job's invariant**: `SiteInv`, the constants at their labels. -/
def Inv (d : DataMem) : Prop := SiteInv e.ws e.rs e.bufs d ∧ TablesIn d fcRdTables

/-- The job's bytes. -/
def J : BitVec 64 → Prop := SiteJ e.ws e.rs e.bufs

end

/-- The claims' effect: the extent's blocks, the model's values of the committed column. -/
def eff : Claim → DataMem → DataMem :=
  blocksEff (bufsRanges e.bufs) (decodeCommitted e.cm (25 * e.n)) (fromCommittedVal e.n e.written e.ext)

section
variable [Host]

/-- **What does not depend on memory**: the stacks, the regions not wrapping and apart. -/
structure Ok (S S' : Nat) : Prop where
  big : S' + 1500 ≤ S
  linStack : ProverAsm.Statement.Keccak.linearStack ≤ S'
  lanesStack : 680 ≤ S'
  noWrap : ∀ q ∈ e.ws, NoWrap q.1 8
  closure : NoWrap e.c 40
  slNoWrap : NoWrap e.sl 24
  extNoWrap : NoWrap e.ext e.extSize
  lenLe : 25 * e.n ≤ e.len
  blocks : 512 * e.written ≤ e.n
  colNoWrap : e.cm.toNat + 200 * e.n ≤ 2 ^ 64
  colExt : Apart e.cm (200 * e.n) e.ext e.extSize
  slotNoWrap : ∀ t < e.written, NoWrap (e.arr + BitVec.ofNat 64 (16 * t)) 16
  tabExt : ∀ p, InTables fcRdTables p → ¬ InRange e.ext e.extSize p

end

/-- What a claim reads: the words, the committed column, the constants. -/
def Rd [Host] (p : BitVec 64) : Prop := (∃ w ∈ e.ws, InRange w.1 8 p) ∨ ∃ r ∈ e.rs, InRange r.1 r.2 p

/-- A claim's calls into the allocator: six for each of its tasks, three blocks allocated and given back. -/
def calls (cl : Claim) : Nat := 6 * (cl.stop - cl.start)

/-- **The trampoline's claims**, for the job of `e` published with the vtable `vt`: the interface of the trampoline's proof. -/
def Claims [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (vt cell : BitVec 64) (stop : MachineState → Prop) : Prop :=
  ClaimRunAlloc rt S T tbs False (forEachJob fromCommittedTrampoline e.data vt e.written) cell e.Inv e.J e.eff
    (blocksW (bufsRanges e.bufs)) (fun _ ↦ e.Rd) calls stop

end FcEnv

end

public section

variable [Host] {e : FcEnv} {S S' : Nat}

/-- What the job asks does not name the cause of a refused request. -/
theorem FcEnv.Ok.because (he : e.Ok S S') (short : Prop) : @FcEnv.Ok e (Host.because short) S S' := by
  because_of he at short

theorem FcEnv.Ok.bufsOk (he : e.Ok S S') : BufsOk e.bufs := by
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb b' hb' hne ↦ ?_⟩ <;>
    simp only [FcEnv.bufs, List.mem_singleton] at hb
  · subst hb; exact he.extNoWrap
  · subst hb; exact (by decide : 0 < 12800)
  · subst hb; exact (by decide : 8 * 12800 ≤ 2 ^ 64)
  · simp only [FcEnv.bufs, List.mem_singleton] at hb'
    exact absurd (hb.trans hb'.symm) hne

/-- A byte that the claims read is off the extent. -/
theorem FcEnv.Ok.rd_off (he : e.Ok S S') {d : DataMem} (hinv : e.Inv d) {p : BitVec 64} (h : e.Rd p) : ¬ InRange e.ext e.extSize p := by
  rcases h with ⟨w, hw, h⟩ | ⟨r, hr, h⟩
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
    exact hinv.1.apart w hw _ (List.mem_singleton_self _) i hi
  · rcases List.mem_append.mp hr with hr | hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact fun hx ↦ not_both_of_apart he.colExt he.colNoWrap he.extNoWrap h hx
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact he.tabExt p ⟨t, ht, h⟩

/-- **The job's blocks**: each task writes its block of the extent, and reads what `FcEnv.Rd` says. -/
theorem FcEnv.Ok.blocksOk (he : e.Ok S S') {cell : BitVec 64} {d : DataMem} (hinv : e.Inv d)
    (hcell : ∀ i < 8, ¬ InRange e.ext e.extSize (cell + BitVec.ofNat 64 i) ∧ ¬ e.Rd (cell + BitVec.ofNat 64 i)) :
    BlocksOk (bufsRanges e.bufs) (decodeCommitted e.cm (25 * e.n)) e.Rd cell := by
  refine blocksOk_bufs he.bufsOk (fun b hb p h hr ↦ ?_) (fun d d' h ↦ decodeCommitted_congr e.cm (by
    have := he.colNoWrap; omega) d d' fun p hp ↦ h p (.inr ⟨(e.cm, 200 * e.n), List.mem_append_left _ (List.mem_singleton_self _), by
      rwa [show 200 * e.n = 8 * (25 * e.n) by omega]⟩)) (fun b hb i hi h ↦ ?_) fun i hi ↦ (hcell i hi).2
  all_goals
    simp only [FcEnv.bufs, List.mem_singleton] at hb
    subst hb
  · exact he.rd_off hinv hr h
  · exact (hcell i hi).1 h

/-- The invariant reads only what a claim reads and the extent's mapping. -/
theorem FcEnv.inv_of_agree {d d' : DataMem} (h : e.Inv d) (hag : ∀ p, e.Rd p → d'.get? p = d.get? p)
    (hm : ∀ p, e.J p → (d'.get? p).isSome) : e.Inv d' := by
  obtain ⟨hsi, htab⟩ := h
  refine ⟨⟨fun w hw ↦ (hsi.words w hw).of_agree fun i hi ↦ hag _ (.inl ⟨w, hw, Run.inRange_add hi⟩),
    fun r hr i hi ↦ hm _ (.inr (.inr ⟨r, hr, Run.inRange_add hi⟩)), fun b hb i hi ↦ hm _ (.inl ⟨b, hb, Run.inRange_add hi⟩), hsi.apart⟩,
    fun t ht ↦ ⟨fun i hi ↦ ?_, (htab t ht).2⟩⟩
  exact (hag _ (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), Run.inRange_add hi⟩)).trans ((htab t ht).1 i hi)

end

end ProverAsm.Witness.X64.Tramp.Fc
