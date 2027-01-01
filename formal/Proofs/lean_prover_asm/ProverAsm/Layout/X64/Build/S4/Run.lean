module

public import ProverAsm.Layout.X64.Build.S4.Start
public import ProverAsm.Layout.X64.Build.S4.FillCall
public import ProverAsm.Layout.X64.Build.Run

/-!
# The tables' fills (S4), 2009 to 2126 (x86-64): the loop

- `prog_ptr`: the word that the code loads for the program's buffer. `f2_step`: the tables' pairs written (2027 to
2060).
- `next_edge`: from after table `t`'s fill or its row's `free` to the next table's head or past the loop. `done_step`,
  `free_step`: the check of the column count and the padding row's `free`.
- `table_step`, `loop_tables`: a table, the tables left. `fills_run`: **the fragment's tables' fills**.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Back
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

/-- After table `t` is done: at the next table's head, or past the loop. -/
@[expose] public def NextS [Host] (cold : Option Nat) (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat)
    (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (cd : Nat) (tb : BitVec 64) (m0 : MachineData) (t : Nat)
    (fr : List (BitVec 64 × Nat)) (s : MachineState) : Prop :=
  (t < 5 ∧ ∃ g, AtT cd m0 (cH (t + 1)) (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 (t + 1) fr (HeadS m0)) g s) ∨
    (t = 5 ∧ ∃ g, AtT cd m0 c2126 (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 (t + 1) fr noS) g s)

public section

variable {Stp : MachineState → Prop}

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr Sp Sf : Nat} {σ0 σ : RtState} {T : Nat}
    {cold : Option Nat}
    {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {cd t : Nat} {m0 d : MachineData} {l : Nat → BitVec 64 × Nat}
  {fr : List (BitVec 64 × Nat)} {wins : Array Win} {bP : Bufs} {ba : BufAddrs} {g : Nat → BitVec 64} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}

/-- **The program's buffer**, loaded from its `Vec`, that nothing of the build writes. -/
theorem prog_ptr (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtT cd m0 cF2 P g st) (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g st.data) :
    (Sym.load 18 8 8).eval (cF2.envAt cd g st.data) = progB m0 := by
  have hb : (cF2.envAt cd g st.data).base 18 = proveBuildLoc.program m0 := hA.fixed.regs .r12
  obtain ⟨-, ⟨pb, ⟨cap, -, p2, -⟩, -⟩, -⟩ := h.args
  have hm := (ProverAsm.Bus.X64.wordAt_of_usizeAt p2).1
  have hw : WordAt m0.dmem (off (proveBuildLoc.program m0) 8) 8
      (wordOf m0.dmem (off (proveBuildLoc.program m0) 8) 8) := ⟨hm, rfl⟩
  refine ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' ?_
  rw [hb]
  refine hw.of_agree fun i hi ↦ ?_
  have hmi := hm i hi
  rw [off, add_ofNat_add] at hmi
  rw [add_ofNat_add]
  have hr : (proveBuildLoc.program m0, 24) ∈ buildReads proveBuildLoc m0 := by simp [buildReads]
  have hin : InRange (proveBuildLoc.program m0) 24 (proveBuildLoc.program m0 + BitVec.ofNat 64 (8 + i)) :=
    inR _ (by omega)
  exact (src_byte h hS8 H.past (r := (proveBuildLoc.program m0, 24))
    (by simp only [srcL, List.mem_append]; exact .inl (.inl (.inl hr))) hin hmi
    (arg_nfr h H.past.sub (r := (proveBuildLoc.program m0, 24)) (List.mem_append_left _ hr) hin)).same

/-- **The tables' pairs written** (2027 to 2060). -/
theorem f2_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hA : AtT cd m0 cF2 (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 0 fr noS) g st) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', AtT cd m0 (cH 0) (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 0 fr
      (HeadS m0)) g' s) st := by
  obtain ⟨wins, bP, l, ba, σ, H, -⟩ := id hA.p
  refine walk_step hp hA tgtF_cut cF2_ok (fun _ hx ↦ absurd hx Bool.false_ne_true) (fun lf tg s ht E hk ↦ ?_) fun lf tg
      lb s ht C hk ↦ ?_
  · rcases tgtF_of ht with ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨hi, rfl⟩
    · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true
    · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true
    · rw [hi, show cF2.i = 2027 from rfl] at hk
      simp only [edF, Bool.and_eq_true, beq_iff_eq] at hk
      exact .done _ (edge_sg h hS8 (Nat.le_refl _) H hA rfl rfl rfl rfl rfl E fun g' _ hg h1 _ ↦
        ⟨wins, bP, l, ba, σ, h1, by
          show g' 221 = _
          rw [hg]
          exact (gOf_some (beq_iff_eq.2 hk.2)).trans (prog_ptr h hS8 hA H)⟩)
  · rcases tgtF_of ht with ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi] at hk <;>
      exact absurd (show false = true from hk) Bool.false_ne_true

/-- **An edge past a table**: to the next table's head, or past the loop. -/
theorem next_edge (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 (t + 1) fr wins bP l ba σ g st.data) (h221 : g 221 = progB m0)
    (hA : AtT cd m0 A P g st) (hrs : A.rs = rsE) {lf : Leaf} {tg : Tgt} {s : MachineState}
    (ht : tgtT t tg.e.B.i = some tg) (E : EdgeAt 227 A g st.data cd lf tg s) (hk : edT A.i tg.e.B.i lf = true) :
    NextS cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr s := by
  rcases tgtT_of ht with ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨-, h5, rfl⟩ | ⟨-, h5, rfl⟩
  · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true
  · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true
  · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true
  · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true
  · exact .inl ⟨h5, edge_sg h hS8 (by decide) H hA hrs rfl rfl rfl rfl E fun g' he _ h1 _ ↦
      ⟨wins, bP, l, ba, σ, h1, (he 221 (by decide)).trans h221⟩⟩
  · exact .inr ⟨h5, edge_sg h hS8 (by decide) H hA hrs rfl rfl rfl rfl E fun _ _ _ h1 _ ↦
      ⟨wins, bP, l, ba, σ, h1, trivial⟩⟩

/-- **After the padding row's `free`** (2125). -/
theorem free_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (ht : t < 6) (hA : AtT cd m0 (cRf t) (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 (t + 1) fr (HeadS m0)) g st) :
    Eventually (step1 Host.exe) (NextS cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr) st := by
  obtain ⟨wins, bP, l, ba, σ, H, h221⟩ := id hA.p
  refine walk_step hp hA tgtT_cut (walks ht).2.2.2.2 (fun _ hx ↦ absurd hx Bool.false_ne_true) (fun lf tg s htg E hk ↦
    .done _ (next_edge h hS8 H h221 hA rfl htg E hk)) fun lf tg lb s _ _ hk ↦ ?_
  unfold clT at hk
  split at hk <;> exact absurd (show false = true from hk) Bool.false_ne_true

omit [Host] in
/-- **`filled` is the column count**: the check after a fill never fails. -/
theorem filled_dead [Kraken.Labels] {env : Env} (h : env.vars 226 = env.vars 222) {cs : List (SBool × Bool)}
    (hr : rfT t 2113 cs = true) (hc : CondsOk env cs) : False := by
  simp only [rfT, show ((2113 : Nat) == 2076) = false from rfl, Bool.false_and, Bool.false_or, beq_self_eq_true,
    Bool.true_and, List.contains_iff_mem] at hr
  have h1 : (!CmpOp.apply .eq .W64 (env.vars 226) (env.vars 222)) = true := mem_of_allOf hc hr
  rw [h, ProverAsm.Bus.X64.Coarsen.eq64, beq_self_eq_true] at h1
  exact absurd h1 (by decide)

/-- **After a table's fill** (2113): the column count checked, the padding row freed. -/
theorem done_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr) (ht : t < 6)
    (hA : AtT cd m0 (cFl t) (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 (t + 1) fr (DoneS σ0 T sc m0 t fr)) g st) :
    Eventually (step1 Host.exe) (NextS cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr) st := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨wins, bP, l, ba, σ, H, h221, h226, hown⟩ := id hA.p
  refine walk_step hp hA tgtT_cut (walks ht).2.2.2.1 (fun _ hx hc ↦ filled_dead h226 hx hc) (fun lf tg s htg E hk ↦
    .done _ (next_edge h hS8 H h221 hA rfl htg E hk)) fun lf tg lb s htg C hk ↦ ?_
  have hi : tg.e.B.i = 2125 := by
    unfold clT at hk
    split at hk <;> first | assumption | exact absurd (show false = true from hk) Bool.false_ne_true
  rw [hi] at htg hk
  obtain rfl := Option.some.inj htg
  simp only [clT, Bool.and_eq_true] at hk
  obtain ⟨hrsp, hrdi⟩ := C.args hk.2
  obtain rfl := Option.some.inj C.lab
  exact (H.free (B := cRf t) h hSr hfree hA rfl rfl (.inl C.stop) C.ok hrsp C.regs (by decide) C.old C.hl hrdi hown.live
    hown.bytes H.past.sub (fun _ hb ↦ hb) hown.new hown.line hown.off).bind fun _ ⟨g', hA'⟩ ↦
      free_step hp h hS8 ht (hA'.imp (let ⟨σ2, h1, h2⟩ := hA'.p; ⟨wins, bP, l, ba, σ2, h1, (h2 221 (by decide)).trans
        h221⟩))

/-- **A table**: its column count, its padding row, its fill; or a stop of `padding` (`PaddingS`) or of the fill. The
build's own code here has no stop but its panics (`PanicOk`). -/
theorem table_stepP (hp : PlacedBut 2656 code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : PanicOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingS Stp rt Sp) (hτ : TausFit a.layout)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb sc.off Stp) (ht : t < 6)
    (hA : AtT cd m0 (cH t) (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) (HeadS m0)) g st) :
    Eventually (step1 Host.exe) (fun s ↦ NextS none Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) s ∨ Stp s) st :=
  (count_step hp h (by omega) hnc ht hA).bind fun _ ⟨_, hA⟩ ↦
    (pad_stepS hp h hSp hpad ht hA).bind fun _ hx ↦ hx.elim (fun ⟨_, hA⟩ ↦
      (fill_step hp h hst hτ hSf hfs ht hA).bind fun _ hx ↦ hx.elim
        (fun ⟨_, hA⟩ ↦ (done_step hp h hSr hfree ht hA).mono fun _ ↦ .inl) fun hx ↦ .done _ (.inr hx))
      fun hx ↦ .done _ (.inr hx)

/-- **A table**: its column count, its padding row, its fill; or a stop of `padding` or of the fill. -/
theorem table_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : StopOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (hτ : TausFit a.layout)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb sc.off Stp) (ht : t < 6)
    (hA : AtT cd m0 (cH t) (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) (HeadS m0)) g st) :
    Eventually (step1 Host.exe) (fun s ↦ NextS none Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) s ∨ Stp s) st :=
  table_stepP hp h ⟨hst.panic⟩ hSr hSf hfree hnc hSp (.of_fail hst.fail hpad) hτ hfs ht hA

/-- **The tables from `t` on**, the padding functions' stops in `Stp` (`PaddingS`). -/
theorem loop_tablesP (hp : PlacedBut 2656 code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : PanicOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingS Stp rt Sp) (hτ : TausFit a.layout)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb sc.off Stp) : ∀ k t g st, t + k = 5 →
    AtT cd m0 (cH t) (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) (HeadS m0)) g st →
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', AtT cd m0 c2126 (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 6
        (freed1 a)
      noS) g' s) ∨ Stp s) st := by
  intro k
  induction k with
  | zero =>
    intro t g st hk hA
    refine (table_stepP hp h hst hSr hSf hfree hnc hSp hpad hτ hfs (by omega) hA).mono fun _ hx ↦ ?_
    rcases hx with (⟨h5, -⟩ | ⟨h5, hx⟩) | hx
    · omega
    · subst h5; exact .inl hx
    · exact .inr hx
  | succ k ih =>
    intro t g st hk hA
    refine (table_stepP hp h hst hSr hSf hfree hnc hSp hpad hτ hfs (by omega) hA).bind fun s hx ↦ ?_
    rcases hx with (⟨-, g', hx⟩ | ⟨h5, -⟩) | hx
    · exact ih (t + 1) g' s (by omega) hx
    · omega
    · exact .done _ (.inr hx)

/-- **The tables from `t` on.** -/
theorem loop_tables (hp : PlacedBut 2656 code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : StopOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (hτ : TausFit a.layout)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb sc.off Stp) : ∀ k t g st, t + k = 5 →
    AtT cd m0 (cH t) (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) (HeadS m0)) g st →
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', AtT cd m0 c2126 (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 6
        (freed1 a)
      noS) g' s) ∨ Stp s) st :=
  loop_tablesP hp h ⟨hst.panic⟩ hSr hSf hfree hnc hSp (.of_fail hst.fail hpad) hτ hfs

omit [Host] in
/-- **The model after the six fills.** -/
theorem LinkP.model {n : Nat} (H : LinkP a n wins bP) : ModelAt a n wins (fillTables bP (winsB a wins) a.fill) :=
  let ⟨b0, h1, h2⟩ := H.ex
  ⟨⟨b0, bP, h1, h2, rfl⟩, H.size, H.states⟩

/-- **At 2126** the witness's facts are the back part's. -/
theorem back_of (hA : AtT cd m0 c2126 (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 6 fr noS) g st) :
    AtT cd m0 c2126 (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (fun _ b ↦ b) fr) g st := by
  obtain ⟨wins, bP, l, ba, σ, H, -⟩ := id hA.p
  refine hA.imp ⟨H.base, H.sbuf, H.rows, wins, _, l, σ, ba, H.link.model, H.past, fun x hx ↦ H.line x ?_, H.bufs⟩
  have := blocks_fills g ba bP (winsB a wins) a.fill 6
  rw [fillsTo_six] at this
  exact this ▸ hx

/-- **The tables' fills** (2009 to 2126): the back part's facts with the tables' columns, or a stop, the padding
functions' stops in `Stp` (`PaddingS`). -/
theorem fills_runP (hp : PlacedBut 2656 code cd) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr)
    (hnc : NCommittedSpec) (hSp : Sp + 8 ≤ S) (hpad : PaddingS Stp rt Sp)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb sc.off Stp) :
    FillsRunP Stp rt S cd T pool wp cell tb sc := by
  intro rt₀ Q σ0 a m0 st hκ hτ hst hL h hx
  have hS8 : 8 ≤ S := by omega
  have hmem : 0 < a.mem.len := by obtain ⟨κ, hκ⟩ := hκ; rw [hκ]; exact Nat.two_pow_pos κ
  rcases start_at h hL hS8 hmem hx with hx | ⟨g, hA⟩
  · exact .done _ (.inl hx)
  refine (start_step hp h hSr hfree hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (f1_step hp h hL hSr hfree hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (f2_step hp h hS8 hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (loop_tablesP hp h hst hSr hSf hfree hnc hSp hpad hτ hfs 5 0 g s rfl hA).mono fun s hx ↦ ?_
  rcases hx with ⟨g, hA⟩ | hx
  swap
  · exact .inl hx
  exact .inr ⟨g, back_of hA⟩

/-- **The tables' fills** (2009 to 2126): the back part's facts with the tables' columns, or a stop. -/
theorem fills_run (hp : PlacedBut 2656 code cd) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr)
    (hnc : NCommittedSpec) (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb sc.off Stp) :
    FillsRun Stp rt S cd T pool wp cell tb sc := fun rt₀ Q σ0 a m0 st hκ hτ hst hL h hx ↦
  fills_runP hp hSr hSf hfree hnc hSp (.of_fail hst.fail hpad) hfs rt₀ Q σ0 a m0 st hκ hτ ⟨hst.panic⟩ hL h hx

end

end

#guard_axioms fills_runP
#guard_axioms fills_run

end ProverAsm.Layout.X64.Build.S4
