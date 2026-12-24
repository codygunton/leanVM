module

public import ProverAsm.Layout.X64.Build.D4Vals
public import NativeRustcX64.Hasher.Bytes

/-!
# The small fill's cell's writes

From the cell's values (`cG4`, cell `i`) the walk writes the cell's four values to the four columns' slots `i`
(`slots4`) and goes to the loop's head with cell `i + 1` (`cL4`), or after the last cell to S5's start (`c6`).
`cG4_step`: the buffers become `writeCell`'s (`Bufs4.cell`), so the facts at the loop's head hold for `i + 1`
(`PL4`), or `P6` with the memory image at the memory's length (`memBuf4_len`).

The written bytes are the frame's, `IN_TASK`'s and the four slots', each in a buffer's block handed out along the
fragment (`cellW_cases`): none of `g_powers`' buffer, S2's blocks, `TABLES` or the bytes D4 reads of the arguments.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (Bufs Win Cell cellIn cellValues writeCell gPowers)
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Parameters (K)

set_option Elab.async false

@[expose] public section

/-- The four slots' ranges, the cut `cG4`'s born regions. -/
def slotLim : List (Nat × Nat × Nat) := [(rN + 1, 0, 8), (rN + 2, 0, 8), (rN + 3, 0, 8), (rN + 4, 0, 8)]

/-- **What a walk from `cG4` may write**: the frame, `IN_TASK` and the four slots. -/
theorem limGen_cG4 : limGen cG4 = lim4 ++ slotLim := by decide

/-- **A word of a `K`** from its 8 bytes. -/
theorem ksAt_of_bytes {d : DataMem} {a : BitVec 64} {v : K} (hnw : NoWrap a 8)
    (h : BytesAt d (a + BitVec.ofNat 64 0) ((List.range 8).map (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 v.lane.toNat)))) :
    KsAt d a [v] := by
  refine ⟨by simpa using hnw, ?_⟩
  have e : [v].flatMap LeanVM.Parameters.K.toBytes = (List.range 8).map (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 v.lane.toNat)) := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, LeanVM.Parameters.K.toBytes]
    rw [show BitVec.ofNat 64 v.lane.toNat = v.lane.toBitVec by
      rw [show v.lane.toNat = v.lane.toBitVec.toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
    exact NativeRustcX64.Hasher.wordBytes_ofBitVec v.lane.toBitVec
  rw [e]
  simpa using h

theorem moreC_true [Kraken.Labels] {env : Env} (h : moreC.eval env = true) : env.vars 24 ≠ env.vars 233 + 1 := by
  simpa [moreC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] using h

theorem moreC_false [Kraken.Labels] {env : Env} (h : moreC.eval env = false) : env.vars 24 = env.vars 233 + 1 := by
  simpa [moreC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] using h

/-- The cell's values: its three words and its count's power of `g`. -/
theorem add1_eval [Kraken.Labels] (env : Env) :
    (Sym.bin .add .W64 (.var 233) (.lit 1)).eval env = env.vars 233 + 1 := by
  simp [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem cellValues_get (gpow : Array K) (page : Option (Array Cell)) (i : Nat) :
    (cellValues gpow page i)[0] = (cellIn page i).word.limb 0 ∧ (cellValues gpow page i)[1] = (cellIn page i).word.limb 1 ∧
      (cellValues gpow page i)[2] = (cellIn page i).word.limb 2 ∧
      (cellValues gpow page i)[3] = gpow.getD (cellIn page i).count 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **A byte D4 reads of the arguments is of no block handed out along the fragment**: the execution's are S1's
(fixed), the memory's blocks' are the start's live blocks. -/
theorem argBytes_notSrc (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {q : BitVec 64}
    (hq : ArgBytes a m0 q) (hs : Src σs T sc m0 [] q) : False := by
  rcases hq with hq | ⟨x, hx, hin⟩
  · have hmem : (proveBuildLoc.exec m0, 296) ∈ buildRegions (tb + addrOf inTaskDtpoffLabel) m0 :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
    exact (fixed_s1 h hS8 ⟨_, hmem, hq⟩).not_src (fun _ h => absurd h List.not_mem_nil) hs
  · have hxt := memBlocks_taken hx
    have hl : x ∈ σs.live := h.2.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_left _ hxt)
    have hla0 : LiveApart σs m0.dmem := h.rtPre.2.2.1
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    rcases hs with ho | hu | ⟨y, hy, hin'⟩
    · exact hla0.1 x hl j hj ho
    · have := (hla0.2.2 x hl).1 j hj
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · rw [List.nil_append] at hy
      exact h.scratchPre _ ⟨y, line_reg hy, hin'⟩
        ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hxt)), inR _ hj⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {R₂ : RtState → MachineData → Prop} {M : Model4}

/-- **From the cell's values** (`cG4`, cell `i`): its four writes, to the loop's head with cell `i + 1` or, after the
last cell, to S5's start with the memory image. -/
theorem cG4_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂)
    (hLA : ∀ {σ : RtState} {d : MachineData}, R₂ σ d → LiveApart σ d.dmem)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cG4 (PG4 R₂ σs T sc pool wp k tb m0 M a) g
      st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cL4 (PL4 R₂ σs T sc pool wp k tb m0 M a)
        g' st2 ∧ (g' 233).toNat = (g 233).toNat + 1) ∨ Done6 k S σs T pool wp sc tb a m0 R₂ M st2) st := by
  obtain ⟨⟨⟨hP, hK4, h5, hlt⟩, hi, hpg⟩, h235, h238, h239, h237, h236, h240⟩ := hA.p
  have hAr : cG4.rs = rs3 ++ [(236, 8), (240, 8), (241, 8), (242, 8), (243, 8)] := rfl
  have hAa : cG4.aliases = c3.aliases ++ [(idx8 (.var 22) (.var 235), rN, 0), (idx8 (.var 227) (.var 233), rN + 1, 0),
      (idx8 (.var 228) (.var 233), rN + 2, 0), (idx8 (.var 229) (.var 233), rN + 3, 0),
      (idx8 (.var 230) (.var 233), rN + 4, 0)] := rfl
  obtain ⟨hPR, h165⟩ := hP
  have hA0 : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cG4
      (P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (memBuf4 M a (g 233).toNat)) g st := { hA with p := ⟨hPR, h165⟩ }
  obtain ⟨⟨⟨hB, σ, ⟨hR, hb3, -, hbuf⟩, hgk⟩, h23⟩, h83, h86, hT, h87⟩ := id hPR
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hla := hLA hR
  set i := (g 233).toNat with hi_def
  have hi16 : i < 2 ^ 16 := by omega
  obtain ⟨⟨h26, hks⟩, -, -, -⟩ := hK4.1
  have hcnt := cell4_count h.counts hi hi16
  -- the windows' slots `i`, in bounds, in their buffers' blocks
  have hlen : ∀ c < 4, i < (memWin M c).len := fun c hc => by rw [(h5 c hc).1]; exact hi
  have hslot : ∀ c < 4, g (240 + c) = slot4At M.ba M.wins c i := fun c hc => by
    rw [h240 c hc, (h5 c hc).2 (Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)), BitVec.add_assoc,
      ← BitVec.ofNat_add, ← Nat.mul_add]
  have hsl := fun c (hc : c < 4) => hbuf.slot hc (hlen c hc)
  -- what the walk writes
  have hWs : ∀ q, InLim (cG4.envAt k g st.data) slotLim q → ∃ c < 4, InRange (slot4At M.ba M.wins c i) 8 q := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ := hq
    have hc : ∃ c < 4, p = (rN + 1 + c, 0, 8) := by
      simp only [slotLim, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩]
    obtain ⟨c, hc, rfl⟩ := hc
    have hrb : (cG4.envAt k g st.data).regions[rN + 1 + c]? = some (g (240 + c), 8) := by
      show (cG4.regions g)[rN + 1 + c]? = _
      rw [Cut.regions_get]
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    refine ⟨c, hc, ?_⟩
    rw [← hslot c hc]
    exact inRange_of_inLim hrb (hA.wf.noWrap _ _ _ hrb) (Nat.le_refl _) ⟨_, List.mem_singleton_self _, hpq⟩
  have hW : ∀ q, InLim (cG4.envAt k g st.data) (lim4 ++ slotLim) q →
      (Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) ∨
        ∃ c < 4, InRange (slot4At M.ba M.wins c i) 8 q := fun q hq =>
    (inLim_append.mp hq).imp (lim4_byteX h hA hAr hg56) (hWs q)
  -- a slot's byte is in its buffer's block, handed out along the fragment, none of `g_powers`'
  have slotBlock : ∀ c < 4, ∀ q, InRange (slot4At M.ba M.wins c i) 8 q →
      ∃ x, FreshB σs T sc [] σ m0 x st.data ∧ x ∈ M.ba.blocks (memBuf4 M a i) ∧ 0 < x.2 ∧
        x ≠ (g 22, 8 * (g 26).toNat) ∧ InRange x.1 x.2 q := fun c hc q hq => by
    obtain ⟨hs, hf, hne, hmem⟩ := hsl c hc
    refine ⟨_, hf, hmem, hf.2.1, hne, ?_⟩
    have hnw := hf.1.2.2.2.1
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact (slot4_in hnw hs).2 j hj
  have hng := hbuf.2.2.2.2.2.1
  refine walkD4 hp hA wkGD4_ok fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leafD4_path hl (by decide) with ⟨h0, -⟩ | ⟨j, hj, hjs⟩ | ⟨j, B, q, hj, hBj, hq, hcs, hg, -⟩
  · exact absurd h0 (by decide)
  · exact (no_stop (by decide) hl hj hjs hc).elim
  rw [hj] at hpc
  have hjs : j ∉ stopSites := by
    rcases cutD4_dom hBj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hok := leafD4_edge hl hj hBj hjs
  have hwr : writesWithin lf.S (lim4 ++ slotLim) = true := by
    have h1 := hok.1
    simp only [edgeGen, Bool.and_eq_true] at h1
    have := writes_of_edgeOk2' (edgeOk2_of_edgeOkF h1.1)
    rwa [limGen_cG4] at this
  have hs := hm.sameOutside_within hA.wf hwr
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  -- the runtime and the blocks handed out across the walk
  obtain ⟨hr', hkb⟩ := hRO.walk hR hk hs fun q hq => by
    rcases hW q hq with hq | ⟨c, hc, hq⟩
    · exact hq.imp_right .inl
    · obtain ⟨x, hx, hmem, hpos, -, hin⟩ := slotBlock c hc q hq
      exact .inr (.inr ⟨x, hx.mono fun _ h => absurd h List.not_mem_nil, hng x hmem hpos, hin⟩)
  have hgp := gPow_walk h hS8 (tk := []) (σ := σ) (fun _ h => absurd h List.not_mem_nil) hs fun q hq => by
    rcases hW q hq with hq | ⟨c, hc, hq⟩
    · exact hq.imp_right .inl
    · obtain ⟨x, hx, hmem, hpos, -, hin⟩ := slotBlock c hc q hq
      exact .inr (.inr ⟨x, hx, hng x hmem hpos, hin⟩)
  -- a byte of a block handed out is no frame's or `IN_TASK`'s
  have notLim : ∀ {y : BitVec 64 × Nat}, FreshB σs T sc [] σ m0 y st.data → ∀ q,
      (Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) → ¬ InRange y.1 y.2 q :=
    fun hf q hq hy => by
      have hsrc := src_fresh hf hy
      rcases hq with hq | hq
      · exact (fixed_frag h hS8 hq).not_src (fun _ h => absurd h List.not_mem_nil) hsrc
      · exact (fixed_it h hS8 hq).not_src (fun _ h => absurd h List.not_mem_nil) hsrc
  -- the cell's values in its slots
  have hbN : ∀ {r j : Nat}, cG4.rs[r]? = some (j, 8) →
      (cG4.envAt k g st.data).regions[r]? = some (g j, 8) := fun {r j} hr => by
    show (cG4.regions g)[r]? = _
    rw [Cut.regions_get, hr]
    rfl
  have hslotAt : ∀ c < 4, ∀ v : Sym, (rN + 1 + c, v) ∈ slots4 → ∀ x : K,
      v.eval (cG4.envAt k g st.data) = BitVec.ofNat 64 x.lane.toNat →
      KsAt st1.data.dmem (slot4At M.ba M.wins c i) [x] := fun c hc v hv x hx => by
    have hrs : cG4.rs[rN + 1 + c]? = some (240 + c, 8) := by
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    have hby := hm.bytesAt_write (hbN hrs) (o := 0) (n := 8) (Nat.le_refl _)
      fun t ht => by rw [Nat.zero_add]; exact leafD4_slots hl _ hv t ht
    rw [hx, hslot c hc] at hby
    exact ksAt_of_bytes (slot4_in (hsl c hc).2.1.1.2.2.2.1 (hsl c hc).1).1 hby
  have hcellV : ∀ c (hc : c < 4), KsAt st1.data.dmem (slot4At M.ba M.wins c i)
      [(cellValues (gPowers a.run.span) (a.run.mem.page 0) i)[c]] := by
    intro c hc
    obtain ⟨e0, e1, e2, e3⟩ := cellValues_get (gPowers a.run.span) (a.run.mem.page 0) i
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [e0]; exact hslotAt 0 (by decide) (.var 238) (by simp [slots4]) _ h238
    · rw [e1]; exact hslotAt 1 (by decide) (.var 239) (by simp [slots4]) _ h239
    · rw [e2]; exact hslotAt 2 (by decide) (.var 237) (by simp [slots4]) _ h237
    · rw [e3]
      obtain ⟨hl3, hg3⟩ := gPowers_get (n := a.run.span) hcnt
      have hget : (gPowers a.run.span).getD (cell4 a i).count 0 = LeanVM.Parameters.g ^ (cell4 a i).count := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hl3)]
        simpa using hg3
      rw [show cellIn (a.run.mem.page 0) i = cell4 a i from rfl, hget]
      refine hslotAt 3 (by decide) (.load rN 0 8) (by simp [slots4]) _ ?_
      have hu := usize_of_ks hks hl3
      rw [hg3] at hu
      refine load_usizeAt ?_
      have hb : (cG4.envAt k g st.data).base rN = g 236 := by
        show ((cG4.regions g)[rN]?.map (·.1)).getD 0 = _
        rw [Cut.regions_get, show cG4.rs[rN]? = some (236, 8) from rfl]
        rfl
      rw [hb, h236, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hu
  -- the buffers after the cell
  have hB' : Bufs4 σs T sc [] m0 M.ba (memBuf4 M a (i + 1)) M.wins g σ st1.data := by
    rw [show memBuf4 M a (i + 1) = writeCell (memBuf4 M a i) M.wins (gPowers a.run.span) (a.run.mem.page 0) i from
      memPre_succ _ _ _ _ _]
    refine hbuf.cell hb3.2.2.1 (fun x hx => hkb [] x hx hx.1.1) (fun c hc _ => hcellV c hc)
      (fun x hx j hj hno => hs _ fun hw => ?_) fun x _ hn => by rw [hgp]; exact hn
    rcases hW _ hw with hl | ⟨c, hc, hq⟩
    · exact notLim hx _ hl (inR _ hj)
    · exact hno c hc (hsl c hc).1 hq
  have hR3 : Blocks3 σs T sc m0 g σ st1.data := by
    obtain ⟨hO, hI, hWb, hn3⟩ := hb3
    unfold Blocks3
    rw [hgp]
    exact ⟨hkb _ _ hO hO.1.1, hkb _ _ hI hI.1.1, hkb _ _ hWb hWb.1.1, hn3⟩
  have hpw := hbuf.2.2.1
  -- what D4 keeps besides the buffers
  have hX : X4 a M g st1.data := by
    refine X4.keep hK4.1 (fun _ _ => rfl) rfl fun q hq => hs q fun hw => ?_
    rcases hW q hw with hl | ⟨c, hc, hqs⟩
    · rcases hq with hq | hq | hq
      · rcases hgk with h0 | hf
        · rw [h0] at hq
          exact absurd hq (by simp [InRange])
        rcases hl with hl | hl
        · exact FreshK_byte hf hq (fixed_frag h hS8 hl).1 (fixed_frag h hS8 hl).2.1
        · exact FreshK_byte hf hq (fixed_it h hS8 hl).1 (fixed_it h hS8 hl).2.1
      · exact notLim hb3.1 q hl hq
      · exact notLim hb3.2.1 q hl hq
    · obtain ⟨x, hx, hmem, hpos, hne, hin⟩ := slotBlock c hc q hqs
      rcases hq with hq | hq | hq
      · rcases hgk with h0 | hf
        · rw [h0] at hq
          exact absurd hq (by simp [InRange])
        · exact live_apart hla hx.1.1 hf.1 hne hin hq
      · exact (List.pairwise_cons.mp hpw).1 x
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)) q hq hin
      · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 x
          (List.mem_cons_of_mem _ hmem) q hq hin
  have hTK : TabKeep m0 st1.data := TabKeep.keep hK4.2.1 fun q hq => hs q fun hw => by
    rcases hW q hw with hl | ⟨c, hc, hqs⟩
    · exact hl.elim (tables_off h hS8 (.inl hq)).2.2.1 (tables_off h hS8 (.inl hq)).2.2.2
    · obtain ⟨x, hx, -, -, -, hin⟩ := slotBlock c hc q hqs
      exact (fixed_tables h hq).not_src (fun _ h => absurd h List.not_mem_nil) (src_fresh hx hin)
  have hArg : ∀ q, ArgBytes a m0 q → st1.data.dmem.get? q = m0.dmem.get? q := fun q hq =>
    (hs q fun hw => by
      rcases inLim_append.mp hw with hl | hl
      · exact args_notRanges3 h hS8 hAr rfl (rex := [rN]) rfl (by decide) hA0 lim4_ranges hq hl
      · obtain ⟨c, hc, hqs⟩ := hWs q hl
        obtain ⟨x, hx, -, -, -, hin⟩ := slotBlock c hc q hqs
        exact argBytes_notSrc h hS8 hq (src_fresh hx hin)).trans (hK4.2.2 q hq)
  -- the facts at any ghosts agreeing below 231
  have hKeep : ∀ g' : Nat → BitVec 64, (∀ j < 231, g' j = g j) →
      P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (memBuf4 M a (i + 1)) g' st1.data ∧
        Keep4 a M m0 g' st1.data := fun g' he => by
    refine ⟨⟨PR.move hPR (fun j hj => he j (by omega)) hm.df (σ' := σ)
      ⟨hr', by unfold Blocks3; rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]; exact hR3, trivial,
        Bufs4.congr (fun j hj => he j (by omega)) hB'⟩ (hgk.imp id fun hf => hf.keep hf.1 hk),
      (he 165 (by omega)).trans h165⟩, X4.keep hX (fun j hj => he j (by omega)) (he 214 (by omega)) fun _ _ => rfl,
      hTK, hArg⟩
  -- the loop's next cell or S5's start
  obtain ⟨h24, hlen64⟩ := start_memLen h hB
  have hi1 : (g 233 + 1).toNat = i + 1 := toNat_add_ofNat (g 233) 1 (by omega)
  have hwin : ∀ c < 4, gOf (σE cG4 B lf.S) (cG4.envAt k g st.data) (227 + c) = g (227 + c) :=
    fun c hc => wins_of_way hq hg _ c hc
  rcases cutD4_dom hBj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals try exact absurd hq List.not_mem_nil
  · -- to `cL4`: the next cell
    obtain rfl := List.mem_singleton.mp hq
    have hlow : ∀ j < 231, gOf (σE cG4 cL4 lf.S) (cG4.envAt k g st.data) j = g j := fun j hj =>
      gOf_low (σE_ge231 (exB := []) (List.append_nil _).symm (fun _ h => absurd h List.not_mem_nil) rfl lf.S) _ hj
    have h232 : gOf (σE cG4 cL4 lf.S) (cG4.envAt k g st.data) 232 = g 232 :=
      gOf_of_sv (hg (232, .var 232) (by simp)) _
    have h233 : gOf (σE cG4 cL4 lf.S) (cG4.envAt k g st.data) 233 = g 233 + 1 :=
      (gOf_of_sv (hg (233, .bin .add .W64 (.var 233) (.lit 1)) (by simp)) _).trans (add1_eval _)
    have hmore := moreC_true (cond_of hc (hcs (moreC, true) (by simp)))
    have hlt1 : i + 1 < a.mem.len := by
      rcases Nat.lt_or_ge (i + 1) a.mem.len with h1 | h1
      · exact h1
      · exfalso
        apply hmore
        show g 24 = g 233 + 1
        rw [h24]
        apply BitVec.eq_of_toNat_eq
        rw [hi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
        show a.mem.len = i + 1
        omega
    refine .done _ (.inl ⟨gOf (σE cG4 cL4 lf.S) (cG4.envAt k g st.data), ?_, by rw [h233, hi1]⟩)
    refine edgeGen_at h hA hAr hAa (B := cL4) (exB := []) (List.append_nil _).symm (alB := [])
      (List.append_nil _).symm rfl (fun _ h => absurd h List.not_mem_nil) hm hpc hok.1 h87 h165
      (fresh2_none (by decide)) (fun _ h => absurd h List.not_mem_nil) (P' := PL4 R₂ σs T sc pool wp k tb m0 M a) ?_
    obtain ⟨hP', hK'⟩ := hKeep _ hlow
    simp only [PL4]
    rw [h233, h232, hi1]
    exact ⟨⟨hP', hK', Win5.congr hwin h5, hlt⟩, hlt1, hpg⟩
  · -- to `c6`: after the last cell
    obtain rfl := List.mem_singleton.mp hq
    have hlow : ∀ j < 231, gOf (σE cG4 c6 lf.S) (cG4.envAt k g st.data) j = g j := fun j hj =>
      gOf_low (σE_ge231 (exB := []) (List.append_nil _).symm (fun _ h => absurd h List.not_mem_nil) rfl lf.S) _ hj
    have hlast := moreC_false (cond_of hc (hcs (moreC, false) (by simp)))
    have hl1 : a.mem.len = i + 1 := by
      have e := congrArg BitVec.toNat hlast
      change (g 24).toNat = (g 233 + 1).toNat at e
      rw [h24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64, hi1] at e
      exact e
    refine .done _ (.inr (.inl ⟨_, edgeGen_at h hA hAr hAa (B := c6) (exB := []) (List.append_nil _).symm (alB := [])
      (List.append_nil _).symm rfl (fun _ h => absurd h List.not_mem_nil) hm hpc hok.1 h87 h165
      (fresh2_none (by decide)) (fun _ h => absurd h List.not_mem_nil) (P' := P6 R₂ σs T sc pool wp k tb m0 M a) ?_⟩))
    obtain ⟨hP', hK'⟩ := hKeep _ hlow
    have e := memBuf4_len (M := M) (a := a) hlt 1
    rw [hl1] at e
    exact ⟨⟨1, Nat.one_pos, e ▸ hP'⟩, hK'.1, hK'.2.1, Win5.congr hwin h5⟩

end

end

end ProverAsm.Layout.X64.Build
