module

public import ProverAsm.Layout.X64.Build.D2Pre
public import ProverAsm.Layout.X64.Build.D2Walks
public import ProverAsm.Layout.X64.Build.S2Step
public import ProverAsm.Layout.X64.Build.D2EndWalks
public import ProverAsm.Layout.X64.Build.S4Bufs

/-!
# The pad tail's dispatch (D2): its inline end, to S3's start

D2's inline path ends at `c1552` (directive 1552) with S2's ghosts and `IN_TASK` set; S3 starts at `c3` (1560),
past `IN_TASK`'s clear, with its own ghosts (`σR`, `c1552V`, `Build.D2EndWalks`). `c1552_c3` is the walk `wE2`
between them: what D2 leaves (`XD2`, `q`'s rest zeroed, `zeroTail`) is `split_stack`'s result on `bufs0`
(`WinsS3`), across the clear (`XD2.clearIt`: `IN_TASK`'s byte is in no block handed out along the fragment,
`it_notFreshB`, so `S2Bufs` stays, `S2Bufs.keep`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Win committedLen carve placedOrder zeroTail splitStack)
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-! ## The facts -/

section
variable [Kraken.Labels]

/-- **What D2 leaves at `c1552`**: `X1038`'s but `q`'s rest, zeroed (`zeroTail`). -/
def XD2 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  ∃ wins placed, committedLen a.stackLayout.mu a.stackLayout.nLanes = some (g 94).toNat ∧
    carve (g 94).toNat (placedOrder a.stackLayout.placements)
      (Array.replicate a.stackLayout.placements.length Win.empty) 0 = some (wins, placed) ∧ g 41 = 210#64 ∧
    S2Bufs σs T sc m0 a (Function.update g 67 (g 95)) (zeroTail (bufs0 (g 94).toNat (stepsOf a)) placed) wins σ d ∧
    Blocks3 σs T sc m0 g σ d ∧ GBuf g d

/-- `S2Bufs` reads ghosts 22, 26, 67, 98, 99 and 173 alone. -/
theorem S2Bufs.congr {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {a : BuildArgs}
    {g g' : Nat → BitVec 64} {b : ProverAsm.Model.Witness.Columns.Bufs} {wins : Array Win} {σ : RtState}
    {d : MachineData} (h : S2Bufs σs T sc m0 a g b wins σ d) (h67 : g' 67 = g 67) (h98 : g' 98 = g 98)
    (h99 : g' 99 = g 99) (h173 : g' 173 = g 173) (h22 : g' 22 = g 22) (h26 : g' 26 = g 26) :
    S2Bufs σs T sc m0 a g' b wins σ d := by
  unfold S2Bufs at h ⊢
  rw [h67, h98, h99, h173, h22, h26]
  exact h

/-- `Blocks3` reads ghosts 98, 99 and 173 alone. -/
theorem Blocks3.congr {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {g g' : Nat → BitVec 64}
    {σ : RtState} {d : MachineData} (h : Blocks3 σs T sc m0 g σ d) (h98 : g' 98 = g 98) (h99 : g' 99 = g 99)
    (h173 : g' 173 = g 173) : Blocks3 σs T sc m0 g' σ d := by
  unfold Blocks3 at h ⊢
  rw [h98, h99, h173]
  exact h

end

section
variable [Host]

/-- **S3's facts at its start with `split_stack`'s result** (`WinsS3`) and `g_powers`' buffer (`GBuf`). -/
abbrev P3W (R : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P3X R (fun σ d => WinsS3 σs T sc m0 a g σ d ∧ GBuf g d) σs T sc pool wp k tb it m0 g d

variable {R R' : RtState → MachineData → Prop} {σs : RtState} {T : Nat} {pool wp : BitVec 64} {k : Nat}
  {tb it : BitVec 64} {m0 : MachineData} {g g' : Nat → BitVec 64} {d : MachineData}

/-- **`PR` in other ghosts** that keep those below `62` and from `83` to `87`: `PR` reads no other. -/
theorem PR.congrLow (hP : PR R σs T pool wp k tb it m0 g d) (he : ∀ j < 62, g' j = g j)
    (he' : ∀ j, 83 ≤ j → j < 88 → g' j = g j) (hr : ∀ σ, R σ d → R' σ d) : PR R' σs T pool wp k tb it m0 g' d := by
  obtain ⟨⟨⟨⟨hdf0, h18, h19, h56, hσ, h26⟩, σ, hrσ, hbuf⟩, h23⟩, h83, h86, hT, h87⟩ := hP
  refine ⟨⟨⟨⟨hdf0, by rw [he 18 (by omega)]; exact h18, by rw [he 19 (by omega)]; exact h19,
    by rw [he 56 (by omega)]; exact h56, fun j h1 h2 => by rw [he j (by omega)]; exact hσ j h1 h2,
    by rw [he 26 (by omega)]; exact h26⟩, σ, hr σ hrσ, ?_⟩, by rw [he 23 (by omega)]; exact h23⟩,
    by rw [he' 83 (by omega) (by omega)]; exact h83, by rw [he' 86 (by omega) (by omega)]; exact h86,
    by rw [he' 84 (by omega) (by omega), he' 85 (by omega) (by omega)]; exact hT,
    by rw [he' 87 (by omega) (by omega)]; exact h87⟩
  rw [he 22 (by omega), he 26 (by omega)]
  exact hbuf

end


section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **At `c1552` with ghost 41 `210`** is at `c1552V`. -/
theorem at2_c1552V (hA : At2 k m0 fsz Out H c1552 P g st) (h41 : g 41 = 210#64) :
    At2 k m0 fsz Out H c1552V P g st :=
  { hA with
    m := { hA.m with
      known := fun w hw i hi => by
        obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
        by_cases hc : (w0.r == 0 && w0.off == 576) = true
        · have e : unsub41 w0 = { w0 with v := .var 41 } := by simp only [unsub41, hc, ↓reduceIte]
          rw [e] at hi ⊢
          have := hA.m.known w0 hw0 i hi
          rw [c1552_576 w0 hw0 hc] at this
          refine this.trans ?_
          show some (Sym.byteOf (BitVec.ofNat 64 210) i) = some (Sym.byteOf (g 41) i)
          rw [h41]
        · have e : unsub41 w0 = w0 := by simp only [unsub41, hc, Bool.false_eq_true, ↓reduceIte]
          rw [e] at hi ⊢
          exact hA.m.known w0 hw0 i hi } }

end

/-! ## The memory D2 leaves, across a write off its blocks -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **`IN_TASK`'s byte is in no block handed out along the fragment**: such a block's bytes are the runtime's at the
start, not data memory then, or a scratch's line; `IN_TASK`'s byte is none of these. -/
theorem it_notFreshB (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState}
    {b : BitVec 64 × Nat} {d : MachineData} (hf : FreshB σs T sc [] σ m0 b d)
    (hq : InRange b.1 b.2 (tb + addrOf inTaskDtpoffLabel)) : False := by
  have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  have hno := (h.read hIt).2.1 0 Nat.one_pos
  have hmap := h.read_mapped hIt 0 Nat.one_pos
  have hq0 : InRange b.1 b.2 (tb + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0) := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hq
  obtain ⟨j, hj, he⟩ := inRange_eq hq0
  rcases hf.1.2.2.2.2 j hj with ho | hu | ⟨x, hx, hin⟩
  · rw [← he] at ho
    exact hno ho
  · rw [← he] at hu
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hmap
    cases hmap
  · rw [List.append_nil] at hx
    rw [← he] at hin
    exact h.scratchPre _ ⟨x, line_reg hx, hin⟩ ⟨_, List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))), inR _ Nat.one_pos⟩

end

/-- A `Vec`'s 24 bytes agreeing: the `Vec` stays. -/
theorem vecAt_agree {d d' : DataMem} {v p : BitVec 64} {n : Nat} (h : VecAt d v p n)
    (hag : ∀ i < 24, d'.get? (v + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i)) : VecAt d' v p n := by
  obtain ⟨cap, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have sh : ∀ o, o + 8 ≤ 24 → ∀ i < 8,
      d'.get? (off v o + BitVec.ofNat 64 i) = d.get? (off v o + BitVec.ofNat 64 i) := fun o ho i hi => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag _ (by omega)
  exact ⟨cap, usizeAt_agree h1 fun i hi => hag i (by omega), usizeAt_agree h2 (sh 8 (by omega)),
    usizeAt_agree h3 (sh 16 (by omega)), h4, h5, h6, h7⟩

section
variable [Kraken.Labels] {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {a : BuildArgs}
  {g : Nat → BitVec 64} {b : ProverAsm.Model.Witness.Columns.Bufs} {wins : Array Win} {σ σ' : RtState}
  {d d' : MachineData}

/-- **`S2Bufs` across a step** that keeps the blocks handed out (`hfr`), each of their bytes, the output and input
words' `Vec`s' buffers' and the windows' among them, and `TABLES`' buffers. -/
theorem S2Bufs.keep (h : S2Bufs σs T sc m0 a g b wins σ d) (hO : FreshB σs T sc [] σ m0 (g 98, 864) d)
    (hI : FreshB σs T sc [] σ m0 (g 99, 648) d) (hW : FreshB σs T sc [] σ m0 (g 173, 16 * nCols) d)
    (hblk : ∀ x, FreshB σs T sc [] σ m0 x d → ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hfr : ∀ x, FreshB σs T sc [] σ m0 x d → FreshB σs T sc [] σ' m0 x d')
    (hgp : gPowBlocks d'.dmem = gPowBlocks d.dmem) : S2Bufs σs T sc m0 a g b wins σ' d' := by
  obtain ⟨ba, hq, hw, hi, hf, hpw, ⟨hsz, hwa⟩, ⟨hbq, hbw, hbi⟩⟩ := h
  have blk : ∀ x, FreshB σs T sc [] σ m0 x d → ∀ o i, o + i < x.2 →
      d'.dmem.get? (off x.1 o + BitVec.ofNat 64 i) = d.dmem.get? (off x.1 o + BitVec.ofNat 64 i) :=
    fun x hx o i hoi => by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hblk x hx _ hoi
  have slot : ∀ (base : BitVec 64) (n : Nat), (base, n) ∈ ba.blocks b → ∀ j (v : LeanVM.Parameters.K),
      8 * j + 8 ≤ n → KsAt d.dmem (off base (8 * j)) [v] → KsAt d'.dmem (off base (8 * j)) [v] :=
    fun base n hx j v hj hk => ksAt_agree hk fun i hi => by
      simp only [List.length_singleton] at hi
      exact blk (base, n) (hf _ hx (by omega)).1 _ _ (by omega)
  have hOw : keccakOutputWords = 36 := rfl
  have hIw : keccakInputWords = 27 := rfl
  refine ⟨ba, hq, fun w hw' => vecAt_agree (hw w hw') fun i hi => blk _ hO _ _ (by omega),
    fun v hv => vecAt_agree (hi v hv) fun i hi' => blk _ hI _ _ (by omega),
    fun x hx hp => ⟨hfr x (hf x hx hp).1, by rw [hgp]; exact (hf x hx hp).2.1, (hf x hx hp).2.2⟩, hpw,
    ⟨hsz, fun c hc => ?_⟩, ⟨fun j v hv => ?_, fun w j v hv => ?_, fun v j u hv => ?_⟩⟩
  · have hc' : c < nCols := hsz ▸ hc
    exact ⟨usizeAt_agree (hwa c hc).1 fun i hi => blk _ hW _ _ (by omega),
      fun hn => usizeAt_agree ((hwa c hc).2 hn) fun i hi => blk _ hW _ _ (by omega)⟩
  · have hj := lt_size_of_getElem? hv
    exact slot _ _ (List.mem_append_left _ List.mem_cons_self) j v (by omega) (hbq j v hv)
  · obtain ⟨hw', hj⟩ := lt_size_of_getD hv
    exact slot _ _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨w, List.mem_range.mpr hw', rfl⟩))) j v (by omega) (hbw w j v hv)
  · obtain ⟨hv', hj⟩ := lt_size_of_getD hv
    exact slot _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv', rfl⟩))
      j u (by omega) (hbi v j u hv)

end

/-- `split_stack`'s result on `bufs0`, from `carve`'s windows and the zeroed rest. -/
theorem splitStack_bufs0 {qLen steps placed : Nat} {pl : List (Option LeanVM.Protocol.Verifier.Placement)}
    {wins : Array Win} (hc : carve qLen (placedOrder pl) (Array.replicate pl.length Win.empty) 0 = some (wins, placed)) :
    splitStack (bufs0 qLen steps) pl = some (zeroTail (bufs0 qLen steps) placed, wins) := by
  have hq : (bufs0 qLen steps).q.size = qLen := by simp [bufs0]
  unfold splitStack
  rw [hq, hc]

/-! ## The walk to S3's start -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- **What D2 leaves across `IN_TASK`'s clear**: memory changed only in `IN_TASK`'s byte keeps the runtime along
the fragment `R` (`RunOk.walk`) and `XD2`: S2's blocks and the buffers are blocks handed out along the fragment,
`g_powers`' buffer is one along the fragment, and `IN_TASK`'s byte is in none of them. -/
theorem XD2.clearIt (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {σ : RtState} {d d' : MachineData} (hk : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem (InRange (tb + addrOf inTaskDtpoffLabel) 1))
    (hbuf : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d)
    (hr : R σ d) (hX : XD2 σs T sc m0 a g σ d) : R σ d' ∧ XD2 σs T sc m0 a g σ d' := by
  obtain ⟨wins, placed, hcl, hcv, h41, hbufs, ⟨hO, hI, hW, hng⟩, hG⟩ := hX
  have hW' : ∀ q, InRange (tb + addrOf inTaskDtpoffLabel) 1 q → Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
      ∃ b, FreshB σs T sc [] σ m0 b d ∧ b ∉ gPowBlocks d.dmem ∧ InRange b.1 b.2 q := fun q hq => .inr (.inl hq)
  obtain ⟨hr', hkb⟩ := hRO.walk hr hk hs hW'
  have hgp := gPow_walk h hS8 (fun _ h => absurd h List.not_mem_nil) hs hW'
  have hblk : ∀ x, FreshB σs T sc [] σ m0 x d → ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i) := fun x hx i hi =>
    hs _ fun hin => by
      obtain ⟨j, hj, he⟩ := inRange_eq hin
      have : j = 0 := by omega
      subst this
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at he
      exact it_notFreshB h hx (he ▸ inR _ hi)
  have hfr : ∀ x, FreshB σs T sc [] σ m0 x d → FreshB σs T sc [] σ m0 x d' := fun x hx => hkb [] x hx hx.1.1
  refine ⟨hr', wins, placed, hcl, hcv, h41, hbufs.keep hO hI hW hblk hfr hgp,
    ⟨hfr _ hO, hfr _ hI, hfr _ hW, by rw [hgp]; exact hng⟩, GBuf.walk h hS8 hbuf hG hs fun q hq => .inr (.inl hq)⟩

/-- **The walk `wE2` from a cut**, its check in `leavesOk`'s form, `A` abstract (so that the check's walk is not
unfolded to unify it). -/
theorem walkE2 (hp : Placed code k) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st) (hw : leavesOk (run code jt cutsE2 A.i A.S) leafE2 = true)
    {Q : MachineState → Prop} (hret : ∀ lf, leafE2 lf = true → lf.stop.RetOk (A.envAt k g st.data) k)
    (cont : ∀ lf, leafE2 lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st :=
  At2.walkOk hp hA hw hret cont

/-- **From D2's inline end to S3's start** (`c1552` to `c3`, the walk `wE2` over `IN_TASK`'s clear): S3's ghosts
are S2's (`σR`), `split_stack`'s result on `bufs0` (`WinsS3`) what D2 leaves (`XD2`). -/
theorem c1552_c3 (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c1552
      (PA R (XD2 σs T sc m0 a) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st1 => ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) c3 (P3W R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0 a) g st1) st := by
  have h41 : g 41 = 210#64 := by
    obtain ⟨⟨⟨-, σ, ⟨-, -, -, -, -, h41, -⟩, -⟩, -⟩, -⟩ := hA.p
    exact h41
  replace hA := at2_c1552V hA h41
  refine walkE2 hp hA wE2_ok (fun lf hl => ?_) fun lf hl st1 hh => ?_
  · simp only [leafE2, Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [hl.1.1]
    trivial
  obtain ⟨hm, -, hpc⟩ := hh
  simp only [leafE2, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨hs, hok⟩, hcov⟩ := hl
  rw [hs] at hpc
  set g' := gOf σR (c1552V.envAt k g st.data) with hg'
  have he : ∀ j, j ≠ 62 → j ≠ 63 → j ≠ 67 → j ≠ 68 → j ≠ 69 → g' j = g j := fun j h1 h2 h3 h4 h5 => by
    have e : σR.lookup j = none := by
      simp only [σR, List.lookup, show (j == 62) = false from beq_false_of_ne h1,
        show (j == 63) = false from beq_false_of_ne h2, show (j == 67) = false from beq_false_of_ne h3,
        show (j == 68) = false from beq_false_of_ne h4, show (j == 69) = false from beq_false_of_ne h5]
    simp only [hg', gOf, sv, e, Option.getD_none]
    rfl
  have h87 : g 87 = addrOf ".LCPI325_0" := hA.p.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := by
    have e := hA.m.aliases (.label ".LCPI325_1") (rD + 2) 0 rfl
    rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at e
    exact e.symm
  have h87' : g' 87 = addrOf ".LCPI325_0" := (he 87 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h87
  -- the walk writes `IN_TASK`'s byte alone
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := hA.p.1.1.1.2.2.2.1
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InRange (tb + addrOf inTaskDtpoffLabel) 1) := by
    have hso := hm.sameOutside_within hA.wf (writes_of_edgeOk2' hok)
    have hb4 : (c1552V.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
      show (c1552V.regions g)[4]? = _
      rw [Cut.regions_get, show c1552V.rs[4]? = some (56, 1) from rfl, Option.map_some, h56]
    exact fun q hq => hso q fun hl => hq (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) hl)
  have hP1 : PA R (XD2 σs T sc m0 a) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0 g st1.data := by
    obtain ⟨⟨⟨-, σ, ⟨hr, hx⟩, hbuf⟩, -⟩, -⟩ := id hA.p
    exact hA.p.move (fun _ _ => rfl) hm.df (XD2.clearIt h hS8 hRO hk hs1 hbuf hr hx)
      (hbuf.imp id fun hf => hf.keep hf.1 hk)
  refine .done _ ⟨g', At2.next (B := c3) (σ := σR) (p := rs3.length) (lim := limE2) (H' := fun _ _ => False)
    (P' := P3W R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0 a) hA hm hpc hok
    (fresh2_none (Nat.le_refl _)) ?_
    (boundsD_at h hA (B := c3) rfl rfl rfl (he 17 (by omega) (by omega) (by omega) (by omega) (by omega)) h87' _)
    (fun q hq => .inl (hq.elim (fun hq => covered_all (fun _ _ => rfl) hcov (by
      rcases inLim_append.mp hq with hq | ⟨t, ht, hr⟩
      · exact hq
      · exact ⟨t, (by decide : ∀ t ∈ limE2, t ∈ c1552V.dirty) t ht, hr⟩)) False.elim)) ?_⟩
  · intro q hq
    simp only [c3, aliasD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl) | rfl | rfl
    · exact hA.m.aliases (.var 83) rPool 0 rfl
    · exact hA.m.aliases (.label ".LCPI325_0") rLcpi0 0 rfl
    · exact hA.m.aliases inTaskS 4 0 rfl
    · exact hA.m.aliases (.label ".LCPI325_1") (rD + 2) 0 rfl
    · dsimp only
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      rfl
  · have h98 := he 98 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h99 := he 99 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h173 := he 173 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h67 : g' 67 = Function.update g 67 (g 95) 67 := by
      rw [Function.update_self]
      rfl
    have h68 : (g' 68).toNat = (g 94).toNat := rfl
    have hX : ∀ σ, R σ st1.data ∧ XD2 σs T sc m0 a g σ st1.data →
        R σ st1.data ∧ Blocks3 σs T sc m0 g' σ st1.data ∧ (WinsS3 σs T sc m0 a g' σ st1.data ∧ GBuf g' st1.data) := by
      rintro σ ⟨hr, wins, placed, hcl, hcv, -, hbufs, hb3, hG⟩
      refine ⟨hr, hb3.congr h98 h99 h173, ⟨(g 94).toNat, _, wins, hcl, h68, splitStack_bufs0 hcv,
        hbufs.congr h67 (h98.trans (Function.update_of_ne (by omega) _ _).symm)
          (h99.trans (Function.update_of_ne (by omega) _ _).symm)
          (h173.trans (Function.update_of_ne (by omega) _ _).symm)
          ((he 22 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
            (Function.update_of_ne (by omega) _ _).symm)
          ((he 26 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
            (Function.update_of_ne (by omega) _ _).symm)⟩, ?_⟩
      unfold GBuf
      rw [he 22 (by omega) (by omega) (by omega) (by omega) (by omega),
        he 26 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hG
    exact ⟨PR.congrLow hP1 (fun j hj => he j (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun j h1 h2 => he j (by omega) (by omega) (by omega) (by omega) (by omega)) hX,
      (he 165 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h165⟩

end

end

end ProverAsm.Layout.X64.Build
