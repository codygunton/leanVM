module

public import ProverAsm.Layout.X64.Build.D4Small
public import ProverAsm.Layout.X64.Build.D4Bufs
public import ProverAsm.Layout.X64.Build.D4Args

/-!
# The small fill's edges that write only the frame and `IN_TASK`

The small fill's cuts (`cP4`, `cL4`, `cC4`, `cG4`) have S3's regions first and their own past them. An edge from
one that writes only `lim4` (the frame, `IN_TASK`) keeps what D4's start holds besides the ghosts: S3's facts and
S4's buffers (`p4b_walk`), the model's links (`X4D.walkX`), `TABLES` (`TabKeep.walkX`) and the bytes D4 reads of the
arguments (`args_walk`). `d4_edge` puts them together with `edgeGen_at`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (Bufs)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **What D4 keeps besides S4's buffers**: the model's links (`X4`), `TABLES` (`TabKeep`) and the bytes it reads of
the arguments (`ArgBytes`), as at the start. -/
def KeepD4 (a : BuildArgs) (M : Model4) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  X4D a M g d ∧ TabKeep m0 d ∧ ∀ q, ArgBytes a m0 q → d.dmem.get? q = m0.dmem.get? q

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState} {ex : List (Nat × Nat)}

/-- **A byte S4's walks may write** (`lim4`) at a cut with S3's regions first is the frame's or `IN_TASK`'s. -/
theorem lim4_byteX (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3 ++ ex) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {q : BitVec 64} (hq : InLim (A.envAt k g st.data) lim4 q) :
    Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
  have hq' : InLim (A.envAt k g st.data) (dirtyB ++ [(4, 0, 1)]) q := hq
  rcases inLim_append.mp hq' with hq | hq
  · exact .inl (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hAr, List.getElem?_append_left (by decide)]; rfl) _)
      h.frame.noWrap (by decide) hq)
  · have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
      show (A.regions g)[4]? = _
      rw [Cut.regions_get, hAr, List.getElem?_append_left (by decide), show rs3[4]? = some (56, 1) from rfl,
        Option.map_some, hg56]
    exact .inr (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) hq)

/-- **`X4` across a walk** that writes only `lim4`, from a cut with S3's regions first whose facts give S3's runtime
(`P4B`). -/
theorem X4D.walkX (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {R : RtState → MachineData → Prop} {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4}
    {b : Bufs} (hA : At2 k m0 8 Out H A (P4B R X σs T sc pool wp k tb m0 M b) g st) (hAr : A.rs = rs3 ++ ex)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' lim4 = true)
    {g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j) (h214 : g' 214 = g 214) (hX : X4D a M g st.data) :
    X4D a M g' st1.data := by
  obtain ⟨hPR, -⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨-, hb3, -⟩, hbuf⟩, -⟩, -⟩ := hPR
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hs := hm.sameOutside_within hA.wf hw
  have noTk : ∀ x ∈ ([] : List (BitVec 64 × Nat)), x ∈ a.taken := fun _ h => absurd h List.not_mem_nil
  refine X4D.keepMem hX he h214 fun q hq => hs q fun hl => ?_
  have hl' := lim4_byteX h hA hAr hg56 hl
  rcases hq with hq | hq | hq
  · rcases hbuf with h0 | hf
    · rw [h0] at hq
      exact absurd hq (by simp [InRange])
    rcases hl' with hl | hl
    · exact FreshK_byte hf hq (fixed_frag h hS8 hl).1 (fixed_frag h hS8 hl).2.1
    · exact FreshK_byte hf hq (fixed_it h hS8 hl).1 (fixed_it h hS8 hl).2.1
  · rcases hl' with hl | hl
    · exact (fixed_frag h hS8 hl).not_src noTk (src_fresh hb3.1 hq)
    · exact (fixed_it h hS8 hl).not_src noTk (src_fresh hb3.1 hq)
  · rcases hl' with hl | hl
    · exact (fixed_frag h hS8 hl).not_src noTk (src_fresh hb3.2.1 hq)
    · exact (fixed_it h hS8 hl).not_src noTk (src_fresh hb3.2.1 hq)

/-- **`TabKeep` across a walk** that writes only `lim4`, from a cut with S3's regions first. -/
theorem TabKeep.walkX (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3 ++ ex) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' lim4 = true) (hT : TabKeep m0 st.data) :
    TabKeep m0 st1.data :=
  TabKeep.keep hT fun q hq => hm.sameOutside_within hA.wf hw q fun hl =>
    (lim4_byteX h hA hAr hg56 hl).elim (tables_off h hS8 (.inl hq)).2.2.1 (tables_off h hS8 (.inl hq)).2.2.2

/-- **What D4 keeps across a walk** that writes only `lim4`, from a cut with S3's regions first and its own
read-only regions past them, to ghosts that keep those below `200` and `214`: S3's facts and S4's buffers
(`p4b_walk`) and `KeepD4`. -/
theorem keepD4_walk [Fact (2 ≤ T)] (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {R : RtState → MachineData → Prop} (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0
      (tkB a) R) {M : Model4} {b : Bufs}
    (hA : At2 k m0 8 Out H A (fun g d => P4B R (fun _ _ _ => True) σs T sc pool wp k tb m0 M b g d ∧
      KeepD4 a M m0 g d) g st) (hAr : A.rs = rs3 ++ ex) (hAl : A.labels = labs1) {rex : List Nat}
    (hAo : A.ro = c3.ro ++ rex) (hrex : ∀ r ∈ rex, rs3.length ≤ r)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' lim4 = true)
    {g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j) (h214 : g' 214 = g 214) :
    P4B R (fun _ _ _ => True) σs T sc pool wp k tb m0 M b g' st1.data ∧ KeepD4 a M m0 g' st1.data := by
  obtain ⟨hP, hX, hT, hK⟩ := hA.p
  have hA' : At2 k m0 8 Out H A (P4B R (fun _ _ _ => True) σs T sc pool wp k tb m0 M b) g st :=
    { hA with p := hP }
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hP.1.1.1.1.2.2.2.1
  exact ⟨p4b_walk h hS8 hRO hA' hAr hm hw he fun _ _ => trivial,
    X4D.walkX h hS8 hA' hAr hm hw he h214 hX, TabKeep.walkX h hS8 hA hAr hg56 hm hw hT,
    args_walk h hS8 hAr hAl hAo hrex hA' hm hw hK⟩

end

end

end ProverAsm.Layout.X64.Build
