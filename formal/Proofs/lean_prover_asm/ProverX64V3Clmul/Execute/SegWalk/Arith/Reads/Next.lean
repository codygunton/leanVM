module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Inv
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: a leaf at a cut

The piece's cuts run as `At2 k r.m 8 r.O r.OutU B (r.PF Q) g st` (`r.At B Q g st`): the frame
over the piece's entry `r.m`, the callees' outer memory `r.O`, a born region's bytes (an own cell,
an overlay bucket, the pending counts' slot) the heap part `r.OutU`, the facts `PF`: the ghosts
`Gh`, the direction flag and the cut's own `Q`.

- `next`: a leaf at a cut, from the edge's check (`edgeOk2`, `covered`);
- `stop`: a leaf at the bounds panic (9665) reaches a stop entry;
- `gh_of`: the ghosts `Gh` across an edge whose `σ` keeps them;
- `same_nw`, `Seg.of_same`: a leaf that writes no memory keeps the machine on its segment;
- `no_al`: a cut without aliases.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

namespace RC

/-- The callees' outer memory of the piece. -/
abbrev O [Kraken.Labels] (r : RC) : BitVec 64 → Prop := FrameAddress.Out r.ctx

/-- **The piece's facts at a cut**: the ghosts, the direction flag clear, the cut's own `Q`. -/
def PF [Kraken.Labels] (r : RC) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh r.c r.isXor r.aa r.ab r.ac g ∧ d.df = false ∧ Q g d

/-- **At cut `B` of the piece**, its own facts `Q`. -/
abbrev At [Host] (k : Nat) (r : RC) (B : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k r.m 8 r.O r.OutU B (r.PF Q) g st

end RC

/-- The ghosts `Gh` names. -/
def ghKeys : List Nat := [17, 20, 56, 57, 58, 59, 62]

/-- The three bounds of every cut (`mk`). -/
def bds : List (Sym × Nat) := [alignFactAt 0 72 16, alignFactAt 0 40 16, alignFact 2 16]

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- **A ghost `σ` does not name is kept.** -/
theorem gOf_keep {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp [gOf, sv, h, Sym.eval]

/-- **The ghosts across an edge** whose `σ` keeps `Gh`'s. -/
theorem gh_of {σ : List (Nat × Sym)} (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hg : Gh r.c r.isXor r.aa r.ab r.ac g) :
    Gh r.c r.isXor r.aa r.ab r.ac (gOf σ (A.envAt k g d)) := by
  simp only [ghKeys, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hσ
  obtain ⟨h17, h20, h56, h57, h58, h59, h62⟩ := hσ
  exact ⟨(gOf_keep h17).trans hg.base, (gOf_keep h20).trans hg.sa, (gOf_keep h56).trans hg.aa,
    (gOf_keep h57).trans hg.ab, (gOf_keep h58).trans hg.ac, (gOf_keep h59).trans hg.tag,
    (gOf_keep h62).trans hg.lk⟩

/-- **The bounds of a cut** over the frame, the segment and the lookup. -/
theorem bounds_of (P : r.Pre) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    (hb : B.bounds = bds) {g : Nat → BitVec 64} (hg : Gh r.c r.isXor r.aa r.ab r.ac g)
    {d : MachineData} : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2 := by
  obtain ⟨b0, -, b2⟩ := base_fs (k := k) hrs (g := g) (d := d)
  rw [hb]
  exact bounds_ok P.pre.align (lk_facts P.hf).2.1 (b0.trans hg.base) (b2.trans hg.lk)

/-- A byte of a born region is the callees' outer memory or was not data memory. -/
theorem born_out {A : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k r.m 8 r.O r.OutU A P' g st) {a : BitVec 64}
    (ha : InLim (A.envAt k g st.data) (A.born.map (bornDirty A.rs)) a) : r.OutU g a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
  have hb' : (A.regions g)[j]? = some (b, sz) := hb
  have hsz : sizeAt A.toCut j = sz := sizeAt_of hb'
  have e : (bornDirty A.rs j).2.2 = sz := hsz
  simp only [bornDirty] at h1
  rw [e] at h2
  obtain ⟨i, hi, rfl⟩ := addr_of_range (by omega) h2
  exact (hA.born j hj b sz hb' i hi).imp id fun h ↦ Option.isNone_iff_eq_none.2 h

/-- **A leaf at a cut**: the edge's check, `dirtyRs` covered, the new regions `Fresh2`, `B`'s
aliases and own facts `Q'`. -/
theorem next {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (P : r.Pre) (hA : r.At k A Q g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} (hok : edgeOk2 σ A B p S A.dirty = true)
    (hcov : dirtyRs.all (covered σ [] A B) = true)
    (hAd : A.dirty = dirtyRs ++ A.born.map (bornDirty A.rs)) {more : List (Nat × Nat)}
    (hBrs : B.rs = rsFS ++ more) (hBb : B.bounds = bds)
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    (hfr : Fresh2 r.m st'.data r.O B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    r.At k B Q' (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  have hg' := gh_of (k := k) (A := A) (d := st.data) hσ hg
  refine hA.next hm hpc hok hfr hal (bounds_of P hBrs hBb hg') (fun a ha ↦ ?_)
    ⟨hg', hm.df.trans hdf, hQ⟩
  rcases ha with ha | ha
  · rcases inLim_append.1 ha with ha | ha <;> rw [hAd] at ha <;> rcases inLim_append.1 ha with ha | ha
    all_goals first
      | exact .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcov ha)
      | exact .inr (born_out hA ha)
  · exact .inr ha

/-- **A leaf that writes no memory** keeps every byte. -/
theorem same_nw {A : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k r.m 8 r.O r.OutU A P' g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hw : writesWithin S [] = true) :
    ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p :=
  fun p ↦ hm.sameOutside_within hA.wf hw p fun ⟨_, hq, _⟩ ↦ nomatch hq

omit [Host] in
/-- **The machine on its segment, memory reading the same.** -/
theorem Seg.of_same [Kraken.Labels] {sc : SegMem GPow} {X : SegHdrs → Prop} {d d' : MachineData}
    (hS : r.Seg sc X d) (he : ∀ p, d'.dmem.get? p = d.dmem.get? p) : r.Seg sc X d' :=
  have ⟨hown, σc, hc, tbc, hs, hX⟩ := hS
  ⟨hown, σc, hc, tbc, hs.of_same he, hX⟩

omit [Host] in
/-- A cut without aliases. -/
theorem no_al {B : Cut2} (h : B.aliases = []) {P : Sym × Nat × Int → Prop} :
    ∀ q ∈ B.aliases, P q := by
  rw [h]
  exact fun _ hq ↦ nomatch hq

/-- **A leaf at the bounds panic** (9665), RSP the frame's `8`: a stop entry. -/
theorem stop {A : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hp : Placed code k)
    (hA : At2 k r.m 8 r.O r.OutU A P' g st) {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more)
    (hgb : g 17 = r.c.R - 8#64) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + 9665)) (hrsp : S.reg .rsp = some (.ptr 0 8)) :
    Eventually (step1 Host.exe) AtStop st' := by
  obtain ⟨d', pc'⟩ := st'
  dsimp only at hpc hm
  subst hpc
  obtain ⟨b0, -, -⟩ := base_fs (k := k) hrs (g := g) (d := st.data)
  have hreg : (A.envAt k g st.data).regions[0]? = some (r.c.R - 8#64, 2808) := by
    rw [regions_fs (k := k) hrs, hgb]; rfl
  have hr : rspOf d' = r.c.R := by
    show d'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [b0, hgb]
    exact BitVec.sub_add_cancel _ _
  have hk := hm.kept_ro hA.wf
  have hnw : NoWrap (r.c.R - 8#64) 2808 := hA.wf.noWrap 0 _ _ hreg
  refine stop898 hp (fun i hi ↦ ?_) (by rw [hr]; unfold NoWrap at *; omega)
  rw [hr]
  exact hk _ (hA.wf.mapped 0 _ _ hreg i (by omega))

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
