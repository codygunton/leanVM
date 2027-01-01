module

public import ProverAsm.Layout.X64.Build.S4.Frees
public import ProverAsm.Layout.X64.Build.T.Tables
public import ProverAsm.Layout.X64.Build.S3.Wins

/-!
# The tables' fills (S4) (x86-64): a table's column count and padding row

- `SG.firm`, `SG.regs1`: a byte of the witness's blocks, and one of the cut's regions, at a call: data memory, none of
the runtime's, off the stack.
- `count_step`: `n_committed_columns` (`cH t` to `cN t`): ghost 222 is the table's column count.
- `pad_step`: `padding` (`cN t` to `cPd t`): the table's padding row in a block of S4's own, its `Vec` at `320(%rsp)`
(`RowS`).
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
    ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Back
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The bytes of table `t`'s padding row. -/
abbrev rowBytes (t : Nat) : Nat := 8 * (kindOf t).padding.size

/-- The program's buffer. -/
def progB (m0 : MachineData) : BitVec 64 := BitVec.ofNat 64 (wordOf m0.dmem (off (proveBuildLoc.program m0) 8) 8)

/-- At the loop's head: ghost 221 is the program's buffer. -/
abbrev HeadS (m0 : MachineData) : (Nat → BitVec 64 × Nat) → BufAddrs → Bufs → RtState → (Nat → BitVec 64) →
    MachineData → Prop :=
  fun _ _ _ _ g _ ↦ g 221 = progB m0

/-- After `n_committed_columns`: ghost 222 is the column count. -/
abbrev CountS (m0 : MachineData) (t : Nat) : (Nat → BitVec 64 × Nat) → BufAddrs → Bufs → RtState → (Nat → BitVec 64) →
    MachineData → Prop :=
  fun _ _ _ _ g _ ↦ g 221 = progB m0 ∧ (g 222).toNat = (kindOf t).nCommittedColumns

/-- **Table `t`'s column count and padding row**: ghost 222 the count, 223 to 225 the row's `Vec`, its buffer a block
of
S4's own. -/
structure RowS [Kraken.Labels] (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (t : Nat)
    (fr : List (BitVec 64 × Nat))
    (l : Nat → BitVec 64 × Nat) (ba : BufAddrs) (bP : Bufs) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) :
    Prop where
  prog : g 221 = progB m0
  count : (g 222).toNat = (kindOf t).nCommittedColumns
  cap : g 223 = BitVec.ofNat 64 (kindOf t).padding.size
  len : g 225 = BitVec.ofNat 64 (kindOf t).padding.size
  ptr : g 224 ≠ 0 ∧ (g 224).toNat % 8 = 0
  own : OwnB σ0 T sc m0 fr l ba bP σ g (g 224, rowBytes t)
  row : KsAt d.dmem (g 224) (kindOf t).padding.toList

end

public section

variable {Stp : MachineState → Prop}

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option
    Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd t : Nat}
  {m0 d d1 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {wins : Array Win} {bP : Bufs}
      {ba : BufAddrs}
  {g : Nat → BitVec 64} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState} {q : BitVec 64}

/-- **A byte of the witness's blocks** at a call from the frame's base. -/
theorem SG.firm (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d) (hrsp : rspOf d = Fragment.fragBase m0)
    {x : BitVec 64 × Nat}
    (hx : x ∈ blocksE g ba bP) (hq : InRange x.1 x.2 q) :
    ¬ σ.own q ∧ (d.dmem.get? q).isSome ∧ ¬ scratch d Sr q ∧ ¬ Fragment.InFrag m0 2888 q := by
  obtain ⟨-, b2, b3, b4⟩ := H.byte hx hq
  have hlo := loose_off (fr := []) h (by omega) (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T)
      b2)
  exact ⟨b4, b3, fun hs ↦ hlo.2.2 (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp
      (ProverX64V3Clmul.Trace.scratchRet_of_scratch hs)), hlo.1⟩

/-- **A byte of the cut's regions** at a call from the frame's base. -/
theorem SG.regs1 (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g st.data) (hA : AtT cd m0 A P g st)
    (hrs : A.rs = rsE) (hAl : A.labels = labs1)
    (H1 : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d1) (hrsp : rspOf d1 = Fragment.fragBase
    m0)
    {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (A.envAt cd g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬ σ.own (b + BitVec.ofNat 64 i) ∧ (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
        ¬ scratch d1 Sr (b + BitVec.ofNat 64 i) := by
  have hS8 : 8 ≤ S := by omega
  rcases H.regs hA hrs hAl hr hi with hx | ⟨x, hx, hin⟩
  · have nl := fun hl ↦ keep_loose h hS8 hx (loose_mono H1.past.sub hl)
    exact ⟨fun ho ↦ nl (H1.past.own _ ho), H1.past.kept _ nl (keep_off h hS8 hx).2.1,
      fun hs ↦ (keep_off h hS8 hx).2.2 (Fragment.callee_scratch h.rtPre.1 hSr hrsp hs).1⟩
  · have := H1.firm h hSr hrsp hx hin
    exact ⟨this.1, this.2.1, this.2.2.1⟩

/-- **Read-only tables of `BuildPre`** at a call from the frame's base. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.tabs (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc
    a
    m0)
    (hSr : Sr + 8 ≤ S)
    {Ex : BitVec 64 → Prop} (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ
    d)
    (hrsp : rspOf d = Fragment.fragBase m0) {ts : List (Label × List UInt8)}
    (hts : ∀ x ∈ ts, x ∈ buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
    tableFillTables ++
      keccakPaddingTables ++ ProverAsm.Statement.Keccak.keccakFTables) :
    TablesAt d Sr ts ∧ ∀ r ∈ tableRegions ts, ∀ i < r.2, ¬ σ.own (off r.1 i) := by
  have rd : ∀ {x}, x ∈ ts → ∀ i < x.2.length, d.dmem.get? ((Kraken.label! x.1).toBitVec + BitVec.ofNat 64 i) =
      m0.dmem.get? ((Kraken.label! x.1).toBitVec + BitVec.ofNat 64 i) ∧
          ¬ σ.own ((Kraken.label! x.1).toBitVec + BitVec.ofNat 64 i) := fun {x} hx i hi ↦
    P.back h (by omega) (List.mem_append_right _ (rod_table (hts x hx))) (inR _ hi) ((h.tables x (hts x hx)).2.1 i hi)
  refine ⟨fun x hx ↦ ?_, fun r hr i hi ↦ ?_⟩
  · obtain ⟨⟨hby, hal⟩, hmap, hnw, hap⟩ := h.tables x (hts x hx)
    exact ⟨⟨fun i hi ↦ (rd hx i hi).1.trans (hby i hi), hal⟩, fun i hi ↦ by rw [(rd hx i hi).1]; exact hmap i hi, hnw,
      (OffStack.callee h.rtPre.1 hSr hrsp ⟨hnw, hap⟩).2⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact (rd hx i hi).2

omit [Host] in
/-- The target of an edge or a call of table `t`, by its directive. -/
theorem tgtT_of {i : Nat} {tg : Tgt} (h : tgtT t i = some tg) :
    i = 2068 ∧ tg = { e := { B := cN t, call := some (methodOf t (·.nCommitted)), res := [(.rax, 222)] } } ∨
    i = 2076 ∧ tg = { e := { B := cPd t, call := some (methodOf t (·.padding)), resM := resPd, clim :=
                        [(0, 328, 352)] } } ∨
    i = 2113 ∧ tg = { e := { B := cFl t, call := some (methodOf t (·.fill)), resM := [(0, 1448, 226)], clim :=
                        [(0, 1448, 1456)] } } ∨
    i = 2125 ∧ tg = { e := { B := cRf t, call := some "free" } } ∨
    i = 2060 ∧ t < 5 ∧ tg = { e := { B := cH (t + 1) } } ∨ i = 2126 ∧ t = 5 ∧ tg = { e := { B := c2126 } } := by
  unfold tgtT at h
  split at h
  · exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  · exact .inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)))
  · split at h
    · rename_i h5
      exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h5, (Option.some.inj h).symm⟩))))
    · cases h
  · split at h
    · rename_i h5
      exact .inr (.inr (.inr (.inr (.inr ⟨rfl, h5, (Option.some.inj h).symm⟩))))
    · cases h
  · cases h

/-- **From a cut of table `t` whose only leaves are stops and the call back at `r`.** -/
theorem call_step (hp : PlacedBut 2656 code cd) (hA : AtT cd m0 A P g st) (hw : walkS t A) {r : Nat}
    (hed : ∀ i lf, edT A.i i lf = false) (hcl : ∀ i lf, clT t A.i i lf = true → i = r) {R : MachineState → Prop}
    (hrf : ∀ cs, rfT t A.i cs = true → CondsOk (A.envAt cd g st.data) cs → False)
    (hc : ∀ lf tg lb s, tgtT t r = some tg → tg.e.B.i = r → CallAt 227 A g st.data cd lf tg lb s → clT t A.i r lf = true
    → Eventually (step1 Host.exe) R s)
    (hi : A.i ∉ near2656 := by first | decide +kernel | exact of_decide_eq_true rfl) :
    Eventually (step1 Host.exe) R st :=
  walk_step (hi := hi) hp hA tgtT_cut hw hrf (fun lf tg _ _ _ hk ↦ absurd ((hed _ lf).symm.trans hk) Bool.false_ne_true) fun lf
      tg lb s ht C hk ↦ by
    have hi := hcl _ _ hk
    exact hc lf tg lb s (hi ▸ ht) hi C (hi ▸ hk)

/-- **`n_committed_columns`** (2060 to 2068). -/
theorem count_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hnc : NCommittedSpec) (ht : t < 6)
    (hA : AtT cd m0 (cH t) (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr (HeadS m0)) g st) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', AtT cd m0 (cN t) (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr
        (CountS m0 t)) g' s) st := by
  obtain ⟨wins, bP, l, ba, σ, H, h221⟩ := id hA.p
  obtain ⟨v, hv, hf⟩ := tableKinds_at ht
  refine call_step hp hA (walks ht).1 (r := 2068) (fun i lf ↦ ?_) (fun i lf hk ↦ ?_)
      (fun _ hx ↦ absurd hx Bool.false_ne_true) fun lf tg lb s
      htg hi C hk ↦ ?_
  · unfold edT
    split <;> rfl
  · unfold clT at hk
    split at hk <;> first | rfl | exact absurd hk Bool.false_ne_true
  obtain rfl := Option.some.inj htg
  simp only [clT, Bool.and_eq_true] at hk
  obtain ⟨hrsp, -⟩ := C.args hk.2
  obtain rfl := Option.some.inj C.lab
  obtain ⟨H1, -⟩ := H.walk h hS8 hA rfl C.hl.1 C.writes (fun _ _ ↦ rfl)
  have hrsp1 : rspOf s.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA rfl C.hl.1 hrsp
  have hstk : StackOk s.data 0 := (H1.past.pre h (Sr := 0) (by omega) hrsp1).1
  have hsp := hnc v (kindOf t) hv 0
  rw [← hf (·.nCommitted)] at hsp
  have he0 : ∀ q, ¬ scratch s.data 0 q := fun q hx ↦ Nat.not_lt_zero _ hx
  refine (hA.call (P' := PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr (CountS m0 t))
    (t := { e := { B := cN t, call := some (methodOf t (·.nCommitted)), res := [(.rax, 222)] } }) C.hl.1 C.ok C.pc rfl
    hsp hstk
    fun st2 hq ↦ ?_).mono fun _ ⟨g', _, hA'⟩ ↦ ⟨g', hA'⟩
  obtain ⟨hsv, hrax, hso, hdf⟩ := hq
  refine ⟨scratch s.data 0, hso, fun q _ hm ↦ hsv.2 q hm, hsv.1, fun _ _ _ _ _ _ hW ↦ (he0 _ hW).elim,
      fresh2_none C.regs,
    fun _ hq ↦ absurd hq List.not_mem_nil, fun _ hq ↦ absurd hq List.not_mem_nil, wins, bP, l, ba, σ, ?_,
    (gC_gok _ _ _ _ st2.data 221 (by simp [exOf])).trans ((gOf_low C.old _ (by omega)).trans h221), hrax⟩
  refine H1.next (fun j hj ↦ (gC_gok _ _ _ _ st2.data j (by simp [exOf]; omega)).trans (gOf_low C.old _ (by omega))) hdf
    (H1.past.own_write h hS8 (fun _ h ↦ h) (fun _ h ↦ h.elim) hsv.2 hso fun q hq ↦ (he0 q hq).elim) fun x hx h0 ↦
    ⟨(H1.byte hx (q := x.1) (by simp [InRange, h0])).1, fun q _ ↦ hso q (he0 q)⟩

/-- **The tables' `padding` functions with their stops in `Stp`**: `PaddingKeptSpec`'s contract, a run from the entry
of `v.padding` to its return or to a stop of `Stp`. -/
@[expose] def PaddingS (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → ∀ σ m, PaddingPre rt S σ kind m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PaddingKeptPost rt S σ kind m st.data) ∨ Stp st)
      ⟨m, Kraken.label! v.padding⟩

/-- `PaddingKeptSpec` gives `PaddingS` for stops that hold every failed allocation. -/
theorem PaddingS.of_fail (hfl : ∀ st, FailStop st → Stp st) (hpad : PaddingKeptSpec rt S) : PaddingS Stp rt S :=
  fun v kind hv σ m hm ↦ (hpad v kind hv σ m hm).mono fun _ hx ↦ hx.imp_right (hfl _)

/-- **`padding`** (2068 to 2076), its stops in `Stp` (`PaddingS`). -/
theorem pad_stepS (hp : PlacedBut 2656 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hpad : PaddingS Stp rt Sr) (ht : t < 6)
    (hA : AtT cd m0 (cN t) (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr (CountS m0 t)) g st) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', AtT cd m0 (cPd t) (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr
        (RowS σ0 T sc m0 t fr)) g' s) ∨
      Stp s) st := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨wins, bP, l, ba, σ, H, h221, h222⟩ := id hA.p
  obtain ⟨v, hv, hf⟩ := tableKinds_at ht
  refine call_step hp hA (walks ht).2.1 (r := 2076) (fun i lf ↦ ?_) (fun i lf hk ↦ ?_)
      (fun _ hx ↦ absurd hx Bool.false_ne_true) fun lf tg lb s
      htg hi C hk ↦ ?_
  · unfold edT
    split <;> rfl
  · unfold clT at hk
    split at hk <;> first | rfl | exact absurd hk Bool.false_ne_true
  obtain rfl := Option.some.inj htg
  simp only [clT, Bool.and_eq_true] at hk
  obtain ⟨hrsp, hrdi⟩ := C.args hk.2
  obtain rfl := Option.some.inj C.lab
  obtain ⟨H1, -⟩ := H.walk h hS8 hA rfl C.hl.1 C.writes (fun _ _ ↦ rfl)
  have P1 := H1.past
  have hF := h.frame
  have hrsp1 : rspOf s.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA rfl C.hl.1 hrsp
  have hb0 : ((cN t).envAt cd g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl _
  have hreg0 := Fragment.region0 (size := 2888) hA rfl st.data
  have hrdi' : reg s.data .rdi = Fragment.fragBase m0 + BitVec.ofNat 64 328 := by
    refine hrdi.trans ?_
    show ((cN t).envAt cd g st.data).base 0 + BitVec.ofInt 64 328 = _
    rw [hb0]
    rfl
  have e328 : Fragment.fragBase m0 + BitVec.ofNat 64 328 = off (rspOf m0) 320 := Fragment.fragBase_add m0 (j := 328) (by
      omega)
  have hG : ∀ q, InRange (reg s.data .rdi) 24 q → Fragment.InFrag m0 2888 q := fun q hq ↦ by
    rw [hrdi', e328] at hq
    exact hF.inFrag_slot (by decide) hq
  have hpre : PaddingPre rt Sr σ (kindOf t) s.data := by
    refine ⟨P1.pre h hSr hrsp1, ?_, H1.base.base.1, fun i hi ↦ (P1.inFrag h hS8 (hG _ (inR _ hi))).2.2,
        ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, fun _ ↦ ?_⟩
    · have h16 := h.2.1
      have h8 := hF.1
      rw [hrsp1, Fragment.fragBase_toNat (m := m0) h8]
      omega
    · obtain rfl := List.mem_singleton.1 hr
      refine ⟨?_, fun i hi ↦ (P1.inFrag h hS8 (hG _ (inR _ hi))).1, ProverAsm.Commit.X64.Keep.GotApart.sub hF.gotApart
          hG⟩
      rw [hrdi', e328]
      exact hF.offStack h.rtPre.1 hSr hrsp1 (by show 0 < 24; decide) (by show 320 + 24 ≤ 2888; decide)
    · refine P1.tabs h hSr hrsp1 fun x hx ↦ ?_
      simp only [List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inr hx)
      · exact .inl (.inl (.inr (by unfold tableFillTables; exact List.mem_append_right _ hx)))
  have hsp := hpad v (kindOf t) hv σ
  rw [← hf (·.padding)] at hsp
  refine (hA.callS (Stp := Stp) (P' := PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr (RowS σ0 T sc m0 t fr))
    (t := { e := { B := cPd t, call := some (methodOf t (·.padding)), resM := resPd, clim := [(0, 328, 352)] } }) C.hl.1
    C.ok C.pc rfl hsp hpre
    fun st2 hq ↦ ?_).mono fun _ hx ↦ hx.imp_left fun ⟨g', _, hA'⟩ ↦ ⟨g', hA'⟩
  obtain ⟨σ', ptr, hpost, hng, hhole, hlive, hdf2, hvec, hcap, hfresh, hrow⟩ := hq
  have hpos := padding_pos ht
  have hrb : rowBytes t = 8 * (kindOf t).padding.size := rfl
  generalize hg' : gC (σB { B := cPd t, call := some (methodOf t (·.padding)), resM := resPd, clim := [(0, 328, 352)] }
      lf.S) [] resPd
    ((cN t).envAt cd g st.data) st2.data = g'
  have he : ∀ j < 223, g' j = g j := fun j hj ↦ by
    rw [← hg']
    exact (gC_gok _ _ _ _ st2.data j (by simp [exOf, resPd]; omega)).trans (gOf_low C.old _ (by omega))
  -- the `Vec`'s words
  obtain ⟨cap', hc', hp', hl', -, -, hnz, hal⟩ := hvec
  have hw223 : g' 223 = BitVec.ofNat 64 (kindOf t).padding.size := by
    rw [← hg']
    show word st2.data.dmem (((cN t).envAt cd g st.data).base 0 + BitVec.ofNat 64 328) = _
    rw [hb0, ← hrdi']
    exact ProverAsm.Bus.X64.word_of_usizeAt hcap
  have hw224 : g' 224 = ptr := by
    rw [← hg']
    show word st2.data.dmem (((cN t).envAt cd g st.data).base 0 + BitVec.ofNat 64 336) = _
    rw [hb0, show Fragment.fragBase m0 + BitVec.ofNat 64 336 = off (reg s.data .rdi) 8 by
        rw [hrdi', off, add_ofNat_add],
      ProverAsm.Bus.X64.word_of_usizeAt hp', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hw225 : g' 225 = BitVec.ofNat 64 (kindOf t).padding.size := by
    rw [← hg']
    show word st2.data.dmem (((cN t).envAt cd g st.data).base 0 + BitVec.ofNat 64 344) = _
    rw [hb0, show Fragment.fragBase m0 + BitVec.ofNat 64 344 = off (reg s.data .rdi) 16 by
        rw [hrdi', off, add_ofNat_add]]
    exact ProverAsm.Bus.X64.word_of_usizeAt hl'
  have hkl : KeepsLive σ σ' := fun b hb ↦ by rw [hlive]; exact List.mem_cons_of_mem _ hb
  -- a byte of the new block: the runtime's at the call or not data memory
  have hsrc : ∀ q, InRange ptr (rowBytes t) q → σ.own q ∨ (s.data.dmem.get? q).isNone := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact (hfresh.1.2.2 j hj).1.imp_right fun hx ↦ hx.resolve_right id
  have P2 : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ'
      st2.data :=
    P1.call h P1.sub (fun _ hb ↦ hb) hSr hrsp1 hpost (fun q hq ↦ .inl (hG q hq)) (fun _ hx ↦ hx.elim) (fun q hq ↦
        (hng q hq).imp_right .inl)
      (fun b hb hn hf ↦ hkl b (P1.live b hb hn hf)) (fun i hi h0 ↦ hkl _ ((P1.tls i hi).2.1 h0))
      (fun b hb hn q hq ↦ by
        rw [hlive] at hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact (hsrc q hq).imp_right .inl
        · exact absurd hb hn) hhole
  -- the witness's blocks stay
  have hsame : ∀ x ∈ blocksE g ba bP, ∀ q, InRange x.1 x.2 q → st2.data.dmem.get? q = s.data.dmem.get? q :=
      fun x hx q hq ↦ by
    obtain ⟨b1, b2, b3, b4⟩ := H1.firm h hSr hrsp1 hx hq
    refine hpost.2.2.2.1 q fun hW ↦ ?_
    rcases hW with hW | hW | hW | hW
    · exact b1 hW
    · exact b3 hW
    · exact b4 (hG q hW)
    · rw [Option.isNone_iff_eq_none.mp hW] at b2
      cases b2
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hfb := Fragment.fragBase_toNat (m := m0) hF.1
  refine ⟨fun q ↦ σ.own q ∨ scratch s.data Sr q ∨ InRange (reg s.data .rdi) 24 q ∨ (s.data.dmem.get? q).isNone,
      hpost.2.2.2.1, fun q hq hmq ↦ ?_,
    hpost.1.1, fun i b' n hr j hj hW ↦ ?_, fresh2_none C.regs, fun _ hq ↦ absurd hq List.not_mem_nil, fun _ hq ↦
        absurd hq List.not_mem_nil,
    wins, bP, l, ba, σ', ?_, ?_⟩
  · refine hpost.1.2 q (fun ho ↦ hq ⟨.inl (ho.resolve_right id), fun hin ↦ ?_⟩) hmq
    exact (P1.inFrag h hS8 (Fragment.inFrag_of_inLim hreg0 hF.noWrap (lim := [(0, 328, 352)]) (by decide) hin)).1
        (ho.resolve_right id)
  · have hno := H.regs1 h hSr hA rfl rfl H1 hrsp1 hr hj
    rcases hW with hW | hW | hW | hW
    · exact (hno.1 hW).elim
    · exact (hno.2.2 hW).elim
    · rw [hrdi', Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hW
      exact ⟨_, List.mem_singleton_self _, _, _, hreg0, by simp only; omega, by simp only; omega⟩
    · rw [Option.isNone_iff_eq_none.mp hW] at hno
      cases hno.2.1
  · exact H1.next (fun j hj ↦ he j (by omega)) (hdf2.trans H1.base.base.1.symm) P2 fun x hx h0 ↦
      ⟨hkl _ (H1.byte hx (q := x.1) (by simp [InRange, h0])).1, hsame x hx⟩
  · have hptr0 : InRange ptr (rowBytes t) ptr := by simp only [InRange, BitVec.sub_self, BitVec.toNat_zero]; omega
    refine ⟨by rw [he 221 (by omega)]; exact h221, by rw [he 222 (by omega)]; exact h222, hw223, hw225, by
        rw [hw224]; exact ⟨hnz, hal⟩, ?_, by rw [hw224]; exact hrow⟩
    rw [hw224]
    refine ⟨hfresh.2.1, fun hy0 hnb ↦ ?_, fun q hq ↦ (hsrc q hq).elim (P1.own q) P1.none, fun i hi hq ↦ ?_, fun hx ↦ ?_⟩
    · exact ((P1.live_or hy0).resolve_left hnb).resolve_right hfresh.2.2
    · refine hfresh.2.2 (hq ▸ (P1.tls i hi).2.1 (Nat.pos_of_ne_zero fun hz ↦ ?_))
      have := congrArg Prod.snd hq
      simp only [lineBlock, hz, Nat.mul_zero] at this
      omega
    · rw [blocks_ghosts (fun j hj ↦ he j (by omega))] at hx
      exact hfresh.2.2 (H1.byte hx hptr0).1

/-- **`padding`** (2068 to 2076). -/
theorem pad_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hfl : ∀ st, FailStop st → Stp st) (hSr : Sr + 8 ≤ S) (hpad : PaddingKeptSpec rt Sr) (ht : t < 6)
    (hA : AtT cd m0 (cN t) (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr (CountS m0 t)) g st) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', AtT cd m0 (cPd t) (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr
        (RowS σ0 T sc m0 t fr)) g' s) ∨
      Stp s) st :=
  pad_stepS hp h hSr (.of_fail hfl hpad) ht hA

end

end

#guard_axioms count_step
#guard_axioms pad_stepS
#guard_axioms pad_step

end ProverAsm.Layout.X64.Build.S4
