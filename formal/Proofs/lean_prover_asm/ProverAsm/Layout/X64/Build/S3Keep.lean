module

public import ProverAsm.Layout.X64.Build.S4Bufs
public import ProverAsm.Layout.X64.Build.FillReads
public import ProverAsm.Layout.X64.Build.D2Run

/-!
# S3 with what it keeps of `split_stack`'s result

S3 rewrites the windows (the words' windows, `q_keccak`'s, the spare slots'). The rest of what S2 and D2 leave at
S3's start stays (`Y3`): the stack's length and `split_stack`'s buffers in memory (`Keep3`), `g_powers`' buffer's
words (`GBuf`) and its block not the windows' (`GWin`), and `build`'s steps at ghost 63 (`Steps2`).

- `Bufs3.keep`, `Bufs3.congr`: `Bufs3` across a step that keeps the blocks' bytes, and in other ghosts;
- `fresh_walk`, `fresh_call`, `freshK_walk`, `freshK_call`: a byte of a block handed out along the fragment, or of
  `g_powers`' buffer, is not one that S3's walks (the frame, `IN_TASK`, the windows) or `block_lanes_into`'s call
  write;
- `keeps3`: S3's steps keep `Y3` (`Keeps3`);
- `s3_runW`: S3 from `c3` with `P3W` to D3's start with `Y3` (`s3_run`);
- `segS3D3_of`: S3 and D3 (`SegS3D3`) from D3 (`SegD3`, from D3's start with `Y3`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Buf Win Bufs)
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Commit.X64.Keep (FreshK)
open LeanVM.Parameters (K)
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords)

set_option Elab.async false

@[expose] public section

/-! ## `Bufs3` across a step -/

section
variable [Kraken.Labels] {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {a : BuildArgs}

/-- `Bufs3` reads ghosts 22, 26, 67, 98, 99 and 173 alone. -/
theorem Bufs3.congr {g g' : Nat → BitVec 64} {ba : BufAddrs} {b : Bufs} {σ : RtState} {d : MachineData}
    (h : Bufs3 σs T sc m0 a g ba b σ d) (h22 : g' 22 = g 22) (h26 : g' 26 = g 26) (h67 : g' 67 = g 67)
    (h98 : g' 98 = g 98) (h99 : g' 99 = g 99) (h173 : g' 173 = g 173) : Bufs3 σs T sc m0 a g' ba b σ d := by
  unfold Bufs3 at h ⊢
  rw [h22, h26, h67, h98, h99, h173]
  exact h

/-- The blocks whose bytes `Bufs3` reads: the words' `Vec` buffers (ghosts 98, 99) and the nonempty buffers. -/
def In3 (ba : BufAddrs) (b : Bufs) (g : Nat → BitVec 64) (x : BitVec 64 × Nat) : Prop :=
  x = (g 98, 864) ∨ x = (g 99, 648) ∨ (x ∈ ba.blocks b ∧ 0 < x.2)

/-- **`Bufs3` stays** across a step from `σ` in `d` to `σ'` in `d'` that keeps the buffers handed out, the bytes of
the blocks `Bufs3` reads (`In3`) and `TABLES`' buffers. -/
theorem Bufs3.keep {g : Nat → BitVec 64} {ba : BufAddrs} {b : Bufs} {σ σ' : RtState} {d d' : MachineData}
    (h : Bufs3 σs T sc m0 a g ba b σ d)
    (hfr : ∀ x, FreshB σs T sc [] σ m0 x d → FreshB σs T sc [] σ' m0 x d')
    (hsame : ∀ x, In3 ba b g x → ∀ q, InRange x.1 x.2 q → d'.dmem.get? q = d.dmem.get? q)
    (hgp : gPowBlocks d'.dmem = gPowBlocks d.dmem) : Bufs3 σs T sc m0 a g ba b σ' d' := by
  obtain ⟨hq, hw, hv, hf, hp, hbq, hbw, hbi⟩ := h
  have h36 : keccakOutputWords = 36 := by decide
  have h27 : keccakInputWords = 27 := by decide
  have slot : ∀ (base : BitVec 64) (n : Nat), (base, n) ∈ ba.blocks b → ∀ j (v : K), 8 * j + 8 ≤ n →
      KsAt d.dmem (off base (8 * j)) [v] → KsAt d'.dmem (off base (8 * j)) [v] := fun base n hx j v hj hk =>
    ksAt_agree hk fun i hi => by
      simp only [List.length_singleton] at hi
      exact hsame (base, n) (.inr (.inr ⟨hx, by omega⟩)) _ (inR2 base (by omega))
  refine ⟨hq, fun w hw' => vecAt_ag (hw w hw') fun q hq' => ?_, fun v hv' => vecAt_ag (hv v hv') fun q hq' => ?_,
    fun x hx hp' => ⟨hfr x (hf x hx hp').1, by rw [hgp]; exact (hf x hx hp').2.1, (hf x hx hp').2.2⟩, hp,
    fun j v h => ?_, fun w j v h => ?_, fun v j u h => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_eq hq'
    exact hsame _ (.inl rfl) _ (inR2 (g 98) (by omega))
  · obtain ⟨i, hi, rfl⟩ := inRange_eq hq'
    exact hsame _ (.inr (.inl rfl)) _ (inR2 (g 99) (by omega))
  · have hj := lt_size_of_getElem? h
    exact slot _ _ (List.mem_append_left _ List.mem_cons_self) j v (by omega) (hbq j v h)
  · obtain ⟨hw', hj⟩ := lt_size_of_getD h
    exact slot _ _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, List.mem_range.mpr hw', rfl⟩)))
      j v (by omega) (hbw w j v h)
  · obtain ⟨hv', hj⟩ := lt_size_of_getD h
    exact slot _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv', rfl⟩))
      j u (by omega) (hbi v j u h)

/-- **Each block `Bufs3` reads** (`In3`) is handed out along the fragment and shares no byte with the windows'. -/
theorem Bufs3.in3 {g : Nat → BitVec 64} {ba : BufAddrs} {b : Bufs} {σ : RtState} {d : MachineData}
    (h : Bufs3 σs T sc m0 a g ba b σ d) (hb3 : Blocks3 σs T sc m0 g σ d) {x : BitVec 64 × Nat} (hx : In3 ba b g x) :
    FreshB σs T sc [] σ m0 x d ∧ BlockApart x (g 173, 16 * nCols) := by
  obtain ⟨-, -, -, hf, hp, -⟩ := h
  have h1 := List.pairwise_cons.mp hp
  have h2 := List.pairwise_cons.mp h1.2
  have h3 := List.pairwise_cons.mp h2.2
  rcases hx with rfl | rfl | ⟨hx, hpos⟩
  · exact ⟨hb3.1, h1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · exact ⟨hb3.2.1, h2.1 _ List.mem_cons_self⟩
  · exact ⟨(hf x hx hpos).1, fun q hq hw => h3.1 x hx q hw hq⟩

end

/-! ## The bytes S3 writes -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **A byte of a block handed out along the fragment** apart from the windows is no byte S3's walks write. -/
theorem fresh_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {σ : RtState} {d : MachineData} {g : Nat → BitVec 64} {x : BitVec 64 × Nat} (hf : FreshB σs T sc [] σ m0 x d)
    (hap : BlockApart x (g 173, 16 * nCols)) {q : BitVec 64} (hq : InRange x.1 x.2 q)
    (hw : Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ InRange (g 173) (16 * nCols) q) :
    False := by
  rcases hw with hw | hw | hw
  · exact (fixed_frag h hS8 hw).not_src (fun _ h => absurd h List.not_mem_nil) (src_fresh hf hq)
  · exact (fixed_it h hS8 hw).not_src (fun _ h => absurd h List.not_mem_nil) (src_fresh hf hq)
  · exact hap q hq hw

/-- **A byte of `g_powers`' buffer** (handed out, `FreshK`) apart from the windows is no byte S3's walks write. -/
theorem freshK_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {σ : RtState} {d : MachineData} {g : Nat → BitVec 64} {x : BitVec 64 × Nat} (hf : FreshK σs σ m0 x d)
    (hap : BlockApart x (g 173, 16 * nCols)) {q : BitVec 64} (hq : InRange x.1 x.2 q)
    (hw : Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ InRange (g 173) (16 * nCols) q) :
    False := by
  have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  rcases hw with hw | hw | hw
  · exact FreshK_byte hf hq (h.frame.isSome h.rtPre.1 hS8 hw) (h.frame.byte hw).1
  · obtain ⟨l, hl, he⟩ := inRange_eq hw
    rw [he] at hq
    exact FreshK_byte hf hq (h.read_mapped hIt l hl) ((h.read hIt).2.1 l hl)
  · exact hap q hq hw

/-- **A byte of a block handed out along the fragment** is no byte a call from the frame's base that writes frame
bytes may change. -/
theorem fresh_call (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {Sb : Nat}
    (hSb : Sb + 8 ≤ S) {σ : RtState} {d : MachineData} (hla : LiveApart σ d.dmem)
    (hrsp : rspOf d = Fragment.fragBase m0) {G : BitVec 64 → Prop} (hG : ∀ q, G q → Fragment.InFrag m0 2888 q)
    {x : BitVec 64 × Nat} (hf : FreshB σs T sc [] σ m0 x d) {q : BitVec 64} (hq : InRange x.1 x.2 q)
    (hw : σ.own q ∨ scratch d Sb q ∨ G q ∨ (d.dmem.get? q).isNone) : False := by
  have hoff := fresh_off h hS8 (fun _ h => absurd h List.not_mem_nil) hf hq
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  rcases hw with ho | hs | hg | hn
  · exact hla.1 _ hf.1.1 j hj ho
  · exact hoff.1 (Fragment.callee_scratch h.rtPre.1 hSb hrsp hs).1
  · exact hoff.2 (hG _ hg)
  · have := hf.1.2.2.1 j hj
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

/-- **A byte of `g_powers`' buffer** (handed out, `FreshK`) is no byte a call from the frame's base that writes
frame bytes may change. -/
theorem freshK_call (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {Sb : Nat}
    (hSb : Sb + 8 ≤ S) {σ : RtState} {d : MachineData} (hla : LiveApart σ d.dmem)
    (hrsp : rspOf d = Fragment.fragBase m0) {G : BitVec 64 → Prop} (hG : ∀ q, G q → Fragment.InFrag m0 2888 q)
    {x : BitVec 64 × Nat} (hf : FreshK σs σ m0 x d) {q : BitVec 64} (hq : InRange x.1 x.2 q)
    (hw : σ.own q ∨ scratch d Sb q ∨ G q ∨ (d.dmem.get? q).isNone) : False := by
  have hstk := h.rtPre.1
  rcases hw with ho | hs | hg | hn
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact hla.1 _ hf.1 j hj ho
  · have hb := (Fragment.callee_scratch hstk hSb hrsp hs).1
    obtain ⟨i, hi, he⟩ := inRange_eq (inRange_mono hb (by omega) : scratchRet m0 S q)
    exact FreshK_byte hf hq (by rw [he]; exact hstk.2.2 i hi) fun ho =>
      h.rtPre.2.2.2.1 _ (inRange_mono hb (by omega)) ho
  · exact FreshK_byte hf hq (h.frame.isSome hstk hS8 (hG q hg)) (h.frame.byte (hG q hg)).1
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have := hf.2.2.1 j hj
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

end

/-! ## S3 keeps `Y3` -/

section
variable [Kraken.Labels]

/-- **What S3 keeps of what S2 and D2 leave**: `Keep3`, `g_powers`' buffer's words (`GBuf`) and block, not the
windows' (`GWin`), the steps at ghost 63 (`Steps2`). -/
def Y3 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  Keep3 σs T sc m0 a g σ d ∧ GBuf g d ∧ GWin g ∧ Steps2 a g 63

/-- `P3W`'s facts give `Y3`. -/
theorem Y3.of_wins {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {a : BuildArgs}
    {g : Nat → BitVec 64} {σ : RtState} {d : MachineData}
    (h : WinsS3 σs T sc m0 a g σ d ∧ GBuf g d ∧ GWin g ∧ Steps2 a g 63) : Y3 σs T sc m0 a g σ d :=
  ⟨h.1.keep3, h.2⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sb : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- `Y3` in other ghosts that keep those below `200`. -/
theorem Y3.congr {g g' : Nat → BitVec 64} {σ : RtState} {d : MachineData} (hy : Y3 σs T sc m0 a g σ d)
    (he : ∀ j < 200, g' j = g j) : Y3 σs T sc m0 a g' σ d := by
  obtain ⟨⟨qLen, b, wins, ba, hcl, h68, hs, hB⟩, hG', hGW, hS⟩ := hy
  refine ⟨⟨qLen, b, wins, ba, hcl, by rw [he 68 (by omega)]; exact h68, hs,
    hB.congr (he 22 (by omega)) (he 26 (by omega)) (he 67 (by omega)) (he 98 (by omega)) (he 99 (by omega))
      (he 173 (by omega))⟩, ?_, ?_, ?_⟩
  · unfold GBuf
    rw [he 22 (by omega), he 26 (by omega)]
    exact hG'
  · unfold GWin
    rw [he 22 (by omega), he 26 (by omega), he 173 (by omega)]
    exact hGW
  · unfold Steps2
    rw [he 63 (by omega)]
    exact hS

/-- **`g_powers`' buffer's words stay** where memory keeps its bytes. -/
theorem GBuf.keepIn {g : Nat → BitVec 64} {d d' : MachineData} (hG : GBuf g d)
    (hs : ∀ q, InRange (g 22) (8 * (g 26).toNat) q → d'.dmem.get? q = d.dmem.get? q) : GBuf g d' := fun j hj =>
  (hG j hj).of_agree fun i hi => hs _ (by rw [add_ofNat_add]; exact inR _ (by omega))

/-- **S3's steps keep `Y3`** (`Keeps3`), with `Sb + 8 ≤ S` bytes of stack for `block_lanes_into`, at a runtime
whose live blocks are apart (`hR`). -/
theorem keeps3 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hSb : Sb + 8 ≤ S)
    (hR : ∀ σ d, R σ d → LiveApart σ d.dmem) : Keeps3 rt Sb σs T sc tb m0 R (Y3 σs T sc m0 a) where
  walk := by
    intro g g' σ d d' W hy hr hb3 hbuf _ hs hW hkb hgp he
    refine Y3.congr (g := g) ?_ he
    obtain ⟨⟨qLen, b, wins, ba, hcl, h68, hsp, hB⟩, hG, hGW, hS⟩ := hy
    refine ⟨⟨qLen, b, wins, ba, hcl, h68, hsp, hB.keep (fun x hf => hkb [] x hf hf.1.1)
      (fun x hx q hq => hs q fun hw => ?_) hgp⟩, ?_, hGW, hS⟩
    · obtain ⟨hf, hap⟩ := hB.in3 hb3 hx
      exact fresh_walk h hS8 hf hap hq (hW q hw)
    · refine hG.keepIn fun q hq => hs q fun hw => ?_
      rcases hbuf with h0 | hf
      · rw [h0] at hq
        exact absurd hq (by simp [InRange])
      rcases hGW with h0 | hne
      · rw [h0] at hq
        exact absurd hq (by simp [InRange])
      exact freshK_walk h hS8 hf (fun q h1 h2 => live_apart (hR σ d hr) hf.1 hb3.2.2.1.1.1 hne h1 h2) hq (hW q hw)
  call := by
    intro g g' σ σ' d d' G hy _ hb3 hbuf _ hrsp hpre hpost hkl hG hkb hgp he
    have hla : LiveApart σ d.dmem := hpre.2.2.1
    have hs := hpost.2.2.2.1
    refine Y3.congr (g := g) ?_ he
    obtain ⟨⟨qLen, b, wins, ba, hcl, h68, hsp, hB⟩, hGB, hGW, hS⟩ := hy
    refine ⟨⟨qLen, b, wins, ba, hcl, h68, hsp, hB.keep (fun x hf => hkb [] x hf (hkl _ hf.1.1))
      (fun x hx q hq => hs q fun hw => ?_) hgp⟩, ?_, hGW, hS⟩
    · exact fresh_call h hS8 hSb hla hrsp hG (hB.in3 hb3 hx).1 hq hw
    · refine hGB.keepIn fun q hq => hs q fun hw => ?_
      rcases hbuf with h0 | hf
      · rw [h0] at hq
        exact absurd hq (by simp [InRange])
      exact freshK_call h hS8 hSb hla hrsp hG hf hq hw

/-- **S3 with what it keeps** (`Y3`): from `c3` with `P3W` (`c1552_c3`'s) to D3's start with `Y3`, or a stop. -/
theorem s3_runW (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSb : Sb + 8 ≤ S) (hbl : BlockLanesIntoSpec rt Sb)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    (hR : ∀ σ d, R σ d → LiveApart σ d.dmem) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c3
      (P3W R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0 a) g st) :
    Eventually (step1 Host.exe)
      (AtD3 k S σs T pool wp sc tb (tb + addrOf inTaskDtpoffLabel) m0 R (Y3 σs T sc m0 a)) st := by
  refine s3_run hp h hS8 hSb hbl hRO (keeps3 h hS8 hSb hR) (fun g σ d hy => hy.2.2.2.ne_zero)
    { hA with p := ?_ }
  obtain ⟨hPR, h165⟩ := hA.p
  obtain ⟨⟨⟨-, σ, ⟨hr, hb, hx⟩, hbuf⟩, -⟩, -⟩ := id hPR
  exact ⟨hPR.move (fun _ _ => rfl) rfl ⟨hr, hb, Y3.of_wins hx⟩ hbuf, h165⟩

/-- **`write_committed`'s dispatch** (D3): from D3's start (`cD3`) with S3's facts and `Y3` to S4's start (`At4`),
or a stop. -/
def SegD3 (k : Nat) (S : Nat) (σs : RtState) (T : Nat) (pool wp tb : BitVec 64) (sc : Scratches) (a : BuildArgs)
    (m0 : MachineData) (R : RtState → MachineData → Prop) : Prop :=
  ∀ g st, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cD3
      (PD3 R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0 (Y3 σs T sc m0 a)) g st →
    Eventually (step1 Host.exe) (fun st2 => At4 k S σs T pool wp tb sc a m0 R st2 ∨ AtStop st2) st

/-- **S3 and D3** (`SegS3D3`) from S3 (`s3_runW`) and D3 (`SegD3`). -/
theorem segS3D3_of (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSb : Sb + 8 ≤ S) (hbl : BlockLanesIntoSpec rt Sb)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    (hR : ∀ σ d, R σ d → LiveApart σ d.dmem)
    (hD3 : SegD3 k S σs T pool wp tb sc a m0 R) : SegS3D3 k S σs T pool wp tb sc a m0 R := fun _ _ hA =>
  (s3_runW hp h hS8 hSb hbl hRO hR hA).bind fun _ h1 => h1.elim (fun ⟨g, hA1⟩ => hD3 g _ hA1) fun hs => .done _ (.inr hs)

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.keeps3
#guard_axioms ProverAsm.Layout.X64.Build.s3_runW
#guard_axioms ProverAsm.Layout.X64.Build.segS3D3_of
