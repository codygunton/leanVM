module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Inv
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Stop

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: a leaf at a cut

- `gh_of`: the ghosts `Gh` across an edge whose `σ` keeps them;
- `next`: a leaf at a cut, from the edge's check (`edgeOk2`, `covered` on the frame, the segment
  and the GOT slot; a write to a region from `3` on lies in a born region, the heap part);
- `stop9665`, `stop10657`: a leaf at the bounds panic or the allocation failure reaches a stop
  entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The ghosts `Gh` names. -/
def ghKeys : List Nat := [17, 20, 27, 30, 32, 33]

/-- A range of the cut's regions from `3` on lies in a born region. -/
def highBorn (A : Cut2) (l : List (Nat × Nat × Nat)) : Bool :=
  l.all fun q ↦ decide (q.1 < 3) || (A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1))

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- **The ghosts across an edge** whose `σ` keeps `Gh`'s. -/
theorem gh_of {σ : List (Nat × Sym)} (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hg : r.Gh g) :
    r.Gh (gOf σ (A.envAt k g d)) := by
  simp only [ghKeys, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hσ
  obtain ⟨h17, h20, h27, h30, h32, h33⟩ := hσ
  exact ⟨(Reads.RC.gOf_keep h17).trans hg.base, (Reads.RC.gOf_keep h20).trans hg.sa,
    (Reads.RC.gOf_keep h27).trans hg.got, (Reads.RC.gOf_keep h30).trans hg.ac,
    (Reads.RC.gOf_keep h32).trans hg.tag, (Reads.RC.gOf_keep h33).trans hg.pc⟩

/-- A byte of a high range, in a born region: the heap part. -/
theorem born_out {A : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k r.m 8 r.O r.OutU A P' g st) {l : List (Nat × Nat × Nat)}
    (hl : highBorn A l = true) {a : BitVec 64} (ha : InLim (A.envAt k g st.data) l a) :
    (∃ q ∈ l, q.1 < 3 ∧ InLim (A.envAt k g st.data) [q] a) ∨ r.OutU g a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.contains_iff_mem] at hq'
  rcases hq' with hlt | ⟨hborn, hsz⟩
  · exact .inl ⟨q, hq, hlt, q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
  · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
    rw [sizeAt_of hb'] at hsz
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact .inr ((hA.born q.1 hborn b sz hb' i hi).imp id fun h ↦ Option.isNone_iff_eq_none.2 h)

omit [Host] in
/-- The ranges of `l` below region `3`. -/
theorem inLim_low {env : Env} {l : List (Nat × Nat × Nat)} {q : Nat × Nat × Nat} (hq : q ∈ l)
    (hlt : q.1 < 3) {a : BitVec 64} (ha : InLim env [q] a) : InLim env (low l) a := by
  obtain ⟨q', hq', rest⟩ := ha
  rw [List.mem_singleton] at hq'
  rw [hq'] at rest
  exact ⟨q, List.mem_filter.2 ⟨hq, by simpa using hlt⟩, rest⟩

/-- **A leaf at a cut**: the edge's check, the frame's, the segment's and the GOT slot's ranges
covered, the others born; `B`'s new regions `Fresh2`, its aliases, its own facts `Q'`. -/
theorem next {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : r.At k A Q g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p S lim = true)
    (hcov : (low (A.dirty ++ lim)).all (covered σ [] A B) = true)
    (hhi : highBorn A (A.dirty ++ lim) = true)
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    (hfr : Fresh2 r.m st'.data r.O B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = [])
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    r.At k B Q' (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  have hg' := gh_of (k := k) (A := A) (d := st.data) hσ hg
  refine hA.next hm hpc hok hfr hal (fun q hq ↦ by rw [hbd] at hq; cases hq) (fun a ha ↦ ?_)
    ⟨hg', hm.df.trans hdf, hQ⟩
  rcases ha with ha | ha
  · rcases born_out hA hhi ha with ⟨q, hq, hlt, hin⟩ | h
    · exact .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcov (inLim_low hq hlt hin))
    · exact .inr h
  · exact .inr ha

/-- **A leaf at a stop**: RSP `R` (region 0's `8`), the 8 bytes below it the frame's. -/
theorem stop_at {A : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {d' : MachineData} (hA : At2 k r.m 8 r.O r.OutU A P' g st)
    (hreg : (A.envAt k g st.data).regions[0]? = some (r.c.R - 8#64, 2808)) {S : SState}
    (hm : Match (A.envAt k g st.data) S d') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {i : Nat} {Stp : MachineState → Prop}
    (hstop : ∀ m : MachineData, Mapped m.dmem (rspOf m - 8#64) 8 → NoWrap (rspOf m - 8#64) 8 →
      Eventually (step1 Host.exe) Stp ⟨m, Host.addrOf (k + i)⟩) :
    Eventually (step1 Host.exe) Stp ⟨d', Host.addrOf (k + i)⟩ := by
  have hr : rspOf d' = r.c.R := by
    show d'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hreg]
    exact BitVec.sub_add_cancel _ _
  have hk := hm.kept_ro hA.wf
  have hnw : NoWrap (r.c.R - 8#64) 2808 := hA.wf.noWrap 0 _ _ hreg
  refine hstop d' (fun i hi ↦ ?_) (by rw [hr]; unfold NoWrap at *; omega)
  rw [hr]
  exact hk _ (hA.wf.mapped 0 _ _ hreg i (by omega))

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
