module

public import ProverAsm.Layout.X64.Build.D4Cell
public import ProverAsm.Layout.X64.Build.D4Wins

/-!
# The small fill's cell's values

From the cell (`cC4`, cell `i`) to its values (`cG4`): the walk reads the cell's count (its `u32` at `24`) and its
words at `0`, `8` and `16`, and places five new regions: the count's `g_powers` entry (region `rN`) and the four
columns' slots `i` (regions `rN + 1` to `rN + 4`). The count is below `g_powers`' length (`CountsBelowSpan`), so the
panic past it is unreachable (`count_false`). The facts at `cG4` are `PG4`.

Each new region lies in a live block handed out along the fragment: the entry in `g_powers`' buffer (`FreshK`), a
slot in its column's buffer (S4's buffers, `Bufs4`). Such a block holds no byte of S3's regions (`live_off3X`); two
live blocks are apart (`LiveApart`, which the runtime `R₂` gives); two columns' slots in one buffer are in windows
apart (`link4_lowApart`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (Bufs Win Cell cellIn gPowers)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- **Where `(%x,%y,8)` is**: `x` plus `8 y`. -/
theorem idx8_eval [Kraken.Labels] (x y : Sym) (env : Env) :
    (idx8 x y).eval env = x.eval env + BitVec.ofNat 64 (8 * (y.eval env).toNat) := by
  simp only [idx8, eval_mkAdd64, eval_mkBin, BinOp.apply, Sym.eval, BitVec.add_zero]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_comm]

/-- **A cell's three words** as `K`s, the cell not wrapping. -/
theorem cell_ks {d : DataMem} {b : BitVec 64} {c : Cell} (h : CellAt d b c) (hnw : NoWrap b 32) :
    KsAt d b [c.word.limb 0, c.word.limb 1, c.word.limb 2] := by
  refine ⟨by unfold NoWrap at hnw ⊢; simp only [List.length_cons, List.length_nil]; omega, ?_⟩
  simpa [LeanVM.Parameters.E.toBytes, List.append_assoc] using h.1

/-- **The model's cell `i`'s count is below `g_powers`' length**, `i` below the memory's length and a page. -/
theorem cell4_count {a : BuildArgs} (hc : CountsBelowSpan a) {i : Nat} (hi : i < a.mem.len) (h16 : i < 2 ^ 16) :
    (cell4 a i).count < a.run.span := by
  have e : a.mem.cell i = cell4 a i := by
    simp only [ProverAsm.Model.Witness.Columns.Memory.cell, cell4, ProverAsm.Model.Witness.Columns.pageLog,
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h16]
    rfl
  exact e ▸ hc i hi

/-- The memory's window `c` in S4's model. -/
abbrev memWin (M : Model4) (c : Nat) : Win := M.wins.getD c Win.empty

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A live block of the sources that is none of S2's blocks** holds no byte of S3's regions, at a cut with S3's
regions first: those but S2's blocks hold `StartByte`s, and S2's blocks are other live blocks. -/
theorem live_off3X (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) {ex : List (Nat × Nat)} (hAr : A.rs = rs3 ++ ex) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") (h165 : g 165 = addrOf ".LCPI325_1")
    {σ : RtState} {d dd : MachineData} (hla : LiveApart σ dd.dmem) (hb3 : Blocks3 σs T sc m0 g σ d)
    {x : BitVec 64 × Nat} (hx : x ∈ σ.live) (hsrc : ∀ q, InRange x.1 x.2 q → Src σs T sc m0 [] q)
    (hne : x ≠ (g 98, 864) ∧ x ≠ (g 99, 648) ∧ x ≠ (g 173, 16 * nCols))
    {r : Nat} (hr : r < rN) {bb : BitVec 64} {n : Nat} (hrb : (A.envAt k g st.data).regions[r]? = some (bb, n))
    {i : Nat} (hi : i < n) : ¬ InRange x.1 x.2 (bb + BitVec.ofNat 64 i) := by
  intro hq
  by_cases hr' : r ≠ 21 ∧ r ≠ 22 ∧ r ≠ 24
  · obtain ⟨ho, hs, -, hl⟩ := rs3_startX h hS8 hA hAr hAl hg h83 h87 h165 hr' hr hrb hi
    rcases hsrc _ hq with hown | hu | ⟨y, hy, hin⟩
    · exact ho hown
    · unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hs
      cases hs
    · rw [List.nil_append] at hy
      exact hl y hy hin
  · have hrb' := hrb
    rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr,
      List.getElem?_append_left hr] at hrb'
    rcases (show r = 21 ∨ r = 22 ∨ r = 24 by omega) with rfl | rfl | rfl
    · rw [rs3_21, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      obtain ⟨rfl, rfl⟩ := hrb'
      exact live_apart hla hx hb3.1.1.1 hne.1 hq (inR _ hi)
    · rw [rs3_22, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      obtain ⟨rfl, rfl⟩ := hrb'
      exact live_apart hla hx hb3.2.1.1.1 hne.2.1 hq (inR _ hi)
    · rw [rs3_24, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      obtain ⟨rfl, rfl⟩ := hrb'
      exact live_apart hla hx hb3.2.2.1.1.1 hne.2.2 hq (inR _ hi)

end

/-- **Two slots of one block** are apart. -/
theorem slots_apart {base : BitVec 64} {L s s' : Nat} (hnw : NoWrap base (8 * L)) (hs : s < L) (hs' : s' < L)
    (hne : s ≠ s') : Apart (base + BitVec.ofNat 64 (8 * s)) 8 (base + BitVec.ofNat 64 (8 * s')) 8 := by
  unfold NoWrap at hnw
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A slot of a block** holds its 8 bytes in the block, and does not wrap. -/
theorem slot4_in {base : BitVec 64} {L s : Nat} (hnw : NoWrap base (8 * L)) (hs : s < L) :
    NoWrap (base + BitVec.ofNat 64 (8 * s)) 8 ∧
      ∀ j < 8, InRange base (8 * L) (base + BitVec.ofNat 64 (8 * s) + BitVec.ofNat 64 j) := by
  refine ⟨?_, fun j hj => off_add_inRange base (by omega)⟩
  unfold NoWrap at hnw ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The memory's window `c`'s slot `j`** in S4's buffers: slot `off + j` of its buffer's block, a nonempty block of
the buffers handed out along the fragment, none of `g_powers`'. -/
theorem Bufs4.slot [Kraken.Labels] {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {M : Model4} {b : Bufs}
    {g : Nat → BitVec 64} {σ : RtState} {d : MachineData} (h : Bufs4 σs T sc [] m0 M.ba b M.wins g σ d) {c : Nat}
    (hc : c < 4) {j : Nat} (hj : j < (memWin M c).len) :
    (memWin M c).off + j < b.len (memWin M c).buf ∧
      FreshB σs T sc [] σ m0 (M.ba.at (memWin M c).buf, 8 * b.len (memWin M c).buf) d ∧
      (M.ba.at (memWin M c).buf, 8 * b.len (memWin M c).buf) ≠ (g 22, 8 * (g 26).toNat) ∧
      (M.ba.at (memWin M c).buf, 8 * b.len (memWin M c).buf) ∈ M.ba.blocks b := by
  obtain ⟨hf, hwl, -, ⟨hsz, -⟩, -, -, hgb⟩ := h
  have hc' : c < M.wins.size := by rw [hsz]; unfold nCols; omega
  have e : memWin M c = M.wins[c] := by simp [memWin, Array.getD, hc']
  have hle := hwl c hc'
  rw [← e] at hle
  have hpos : 0 < b.len (memWin M c).buf := by omega
  have hmem := List.mem_of_getElem? (blocks_get M.ba hpos)
  exact ⟨by omega, hf _ hmem (Nat.mul_pos (by decide) hpos), hgb _ hmem (Nat.mul_pos (by decide) hpos), hmem⟩

/-- **S4's nonempty buffers are none of S2's blocks**, all pairwise apart. -/
theorem Bufs4.ne3 [Kraken.Labels] {σs : RtState} {T : Nat} {sc : Scratches} {tk : List (BitVec 64 × Nat)}
    {m0 : MachineData} {ba : BufAddrs} {b : Bufs} {wins : Array Win} {g : Nat → BitVec 64} {σ : RtState}
    {d : MachineData} (h : Bufs4 σs T sc tk m0 ba b wins g σ d) {x : BitVec 64 × Nat} (hx : x ∈ ba.blocks b)
    (hpos : 0 < x.2) : x ≠ (g 98, 864) ∧ x ≠ (g 99, 648) ∧ x ≠ (g 173, 16 * nCols) := by
  obtain ⟨-, -, hpw, -⟩ := h
  have self : InRange x.1 x.2 x.1 := by
    unfold InRange
    rw [BitVec.sub_self]
    exact hpos
  obtain ⟨h1, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨h2, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨h3, -⟩ := List.pairwise_cons.mp hpw
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
  · exact h1 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) x.1 (he ▸ self) self
  · exact h2 x (List.mem_cons_of_mem _ hx) x.1 (he ▸ self) self
  · exact h3 x hx x.1 (he ▸ self) self

/-- **Two of the memory's windows' slots `j`** share no byte: in two buffers, their blocks are apart; in one, the
windows are (`Win.Apart`). -/
theorem Bufs4.slots_disjoint [Kraken.Labels] {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData}
    {M : Model4} {b : Bufs} {g : Nat → BitVec 64} {σ : RtState} {d : MachineData}
    (h : Bufs4 σs T sc [] m0 M.ba b M.wins g σ d) {c c' : Nat} (hc : c < 4) (hc' : c' < 4)
    (hap : (memWin M c).Apart (memWin M c')) {j : Nat} (hj : j < (memWin M c).len) (hj' : j < (memWin M c').len)
    {q : BitVec 64} (h1 : InRange (M.ba.at (memWin M c).buf + BitVec.ofNat 64 (8 * ((memWin M c).off + j))) 8 q)
    (h2 : InRange (M.ba.at (memWin M c').buf + BitVec.ofNat 64 (8 * ((memWin M c').off + j))) 8 q) : False := by
  obtain ⟨hs, hf, -, -⟩ := h.slot hc hj
  obtain ⟨hs', hf', -, -⟩ := h.slot hc' hj'
  have hnw := hf.1.2.2.2.1
  have hnw' := hf'.1.2.2.2.1
  obtain ⟨i1, hi1, rfl⟩ := inRange_eq h1
  obtain ⟨i2, hi2, he2⟩ := inRange_eq h2
  by_cases hb : (memWin M c).buf = (memWin M c').buf
  · have hsne : (memWin M c).off + j ≠ (memWin M c').off + j := by
      rcases hap with hb' | ho | ho
      · exact absurd hb hb'
      · omega
      · omega
    rw [← hb] at h2 hs'
    exact Fragment.not_apart (slot4_in hnw hs).1 (slot4_in hnw hs').1 (inR _ hi1) h2 (slots_apart hnw hs hs' hsne)
  · obtain ⟨-, -, hpw, -⟩ := h
    have hpw1 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2
    exact bufs_apart hpw1 hb (by omega) (by omega) ((slot4_in hnw hs).2 i1 hi1)
      (he2 ▸ (slot4_in hnw' hs').2 i2 hi2)

section
variable [Host] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData}

/-- **A byte of the sources** (no block given back) is D4's outer memory or unmapped at the start. -/
theorem out_of_src (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {q : BitVec 64}
    (hq : Src σs T sc m0 [] q) : Out4 S σs pool wp T sc tb m0 a q ∨ m0.dmem.get? q = none := by
  rcases outB_of_src h hS8 hq with ho | hu | ⟨x, hx, -⟩
  · exact .inl (.inl ho)
  · exact .inr (Option.isNone_iff_eq_none.mp hu)
  · cases hx

end

/-- Bytes in a block of data memory are data memory. -/
theorem mapped_of_in {d : DataMem} {x : BitVec 64 × Nat} (hx : Mapped d x.1 x.2) {b : BitVec 64} {n : Nat}
    (hin : ∀ j < n, InRange x.1 x.2 (b + BitVec.ofNat 64 j)) : Mapped d b n := fun j hj => by
  obtain ⟨i, hi, he⟩ := inRange_eq (hin j hj)
  rw [he]
  exact hx i hi

section
variable [Host]

/-- **The facts at the cell's values `cG4`**: `PL4`'s; the cell's count (ghost 235) and words `0`, `8`, `16` (ghosts
238, 239, 237) the model's cell `i`'s; the count's `g_powers` entry at ghost 236 and window `c`'s slot `i` at ghost
`240 + c`. -/
def PG4 (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4) (a : BuildArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PL4 R₂ σs T sc pool wp k tb m0 M a g d ∧ g 235 = BitVec.ofNat 64 (cell4 a (g 233).toNat).count ∧
    g 238 = BitVec.ofNat 64 ((cell4 a (g 233).toNat).word.limb 0).lane.toNat ∧
    g 239 = BitVec.ofNat 64 ((cell4 a (g 233).toNat).word.limb 1).lane.toNat ∧
    g 237 = BitVec.ofNat 64 ((cell4 a (g 233).toNat).word.limb 2).lane.toNat ∧
    g 236 = g 22 + BitVec.ofNat 64 (8 * (cell4 a (g 233).toNat).count) ∧
    ∀ c < 4, g (240 + c) = g (227 + c) + BitVec.ofNat 64 (8 * (g 233).toNat)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {R₂ : RtState → MachineData → Prop} {M : Model4}

/-- **From the cell to its values** (`cC4` to `cG4`): the count's `g_powers` entry and the columns' slots `i`, five
new regions; the count below `g_powers`' length, so no panic. -/
theorem cC4_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂)
    (hLA : ∀ {σ : RtState} {d : MachineData}, R₂ σ d → LiveApart σ d.dmem)
    (hL : Link4 a M) (hpl : 179 ≤ a.stackLayout.placements.length) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cC4 (PC4 R₂ σs T sc pool wp k tb m0 M a) g
      st) :
    Eventually (step1 Host.exe) (fun st2 =>
      ∃ g', At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cG4 (PG4 R₂ σs T sc pool wp k tb m0 M a)
        g' st2 ∧ g' 233 = g 233) st := by
  obtain ⟨⟨⟨hP, hK4, h5, hlt⟩, hi, hpg⟩, hcell⟩ := hA.p
  have hAr : cC4.rs = rs3 ++ [(234, 32)] := rfl
  have hAo : cC4.ro = c3.ro ++ [rN] := rfl
  have hAa : cC4.aliases = c3.aliases ++ [] := (List.append_nil _).symm
  have hrex : ∀ r ∈ [rN], rs3.length ≤ r := by decide
  have hA' : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cC4
      (fun g' d => P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (memBuf4 M a (g 233).toNat) g' d ∧
        Keep4 a M m0 g' d) g st := { hA with p := ⟨hP, hK4⟩ }
  obtain ⟨⟨⟨hB, σ, ⟨hR, hb3, -, hbuf⟩, hgk⟩, -⟩, h83, -, -, h87⟩ := hP.1
  have h165 : g 165 = addrOf ".LCPI325_1" := hP.2
  have hg3 : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧
      g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧ g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hla := hLA hR
  have hi16 : (g 233).toNat < 2 ^ 16 := by omega
  have hcnt := cell4_count h.counts hi hi16
  obtain ⟨⟨h26, hks⟩, -, -, -⟩ := hK4.1
  have hG : ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st.data := by
    refine hgk.resolve_left fun h0 => ?_
    rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at h26
    omega
  have hspan : a.run.span < 2 ^ 64 := h26 ▸ (g 26).isLt
  -- the cell's words, read at its base
  have hbN : (cC4.envAt k g st.data).base rN = g 234 := by
    show ((cC4.regions g)[rN]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, show cC4.rs[rN]? = some (234, 32) from rfl]
    rfl
  have hrN : (cC4.envAt k g st.data).regions[rN]? = some (g 234, 32) := by
    show (cC4.regions g)[rN]? = _
    rw [Cut.regions_get, show cC4.rs[rN]? = some (234, 32) from rfl]
    rfl
  have hks3 := cell_ks hcell (hA.wf.noWrap rN _ _ hrN)
  have hcount : (cC4.envAt k g st.data).load rN 24 4 = BitVec.ofNat 64 (cell4 a (g 233).toNat).count :=
    word_load (by rw [hbN]; exact hcell.2)
  have hlimb : ∀ c (hc : c < 3), (cC4.envAt k g st.data).load rN (8 * c) 8 =
      BitVec.ofNat 64 ([(cell4 a (g 233).toNat).word.limb 0, (cell4 a (g 233).toNat).word.limb 1,
        (cell4 a (g 233).toNat).word.limb 2][c]'(by simpa using hc)).lane.toNat := fun c hc =>
    load_usizeAt (by rw [hbN]; exact usize_of_ks hks3 (by simpa using hc))
  -- no panic: the count is below `g_powers`' length
  have no_stopC : ∀ lf, leafD4Ok cC4 lf = true → ∀ j, lf.stop = .at j → j ∈ stopSites →
      CondsOk (cC4.envAt k g st.data) lf.conds → False := by
    intro lf hl j hj hjs hc
    rcases leafD4_cases hl with ⟨j', hj', -, -, hpn⟩ | ⟨j', B, hj', hB, -⟩ | ⟨l, r, hj', -⟩
    · rw [hj] at hj'
      cases hj'
      obtain ⟨p, hp, hall⟩ := stop_panic hpn hj hjs hc
      rw [show panicsD4 cC4 = [pCount] from rfl, List.mem_singleton] at hp
      subst hp
      refine count_false ?_ hall
      rw [hcount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      show _ < (g 26).toNat
      omega
    · rw [hj] at hj'
      cases hj'
      obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ | ⟨rfl, -⟩ := cutD4_dom hB <;> revert hjs <;> decide
    · rw [hj] at hj'
      cases hj'
  refine walkD4 hp hA wkCD4_ok fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leafD4_path hl (by decide) with ⟨h0, -⟩ | ⟨j, hj, hjs⟩ | ⟨j, B, q, hj, hBj, hq, hcs, hg, -⟩
  · exact absurd h0 (by decide)
  · exact (no_stopC lf hl j hj hjs hc).elim
  rw [hj] at hpc
  have hjs : j ∉ stopSites := by
    rcases cutD4_dom hBj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hok := leafD4_edge hl hj hBj hjs
  have hw : writesWithin lf.S lim4 = true := writes_lim4 hok.1 (by decide) (by decide)
  have hkept : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  rcases cutD4_dom hBj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals try exact absurd hq List.not_mem_nil
  -- to `cG4`
  obtain rfl := List.mem_singleton.mp hq
  set G' := gOf (σE cC4 cG4 lf.S) (cC4.envAt k g st.data) with hG'
  have hlow : ∀ j < 231, G' j = g j := fun j hj =>
    gOf_low (σE_ge231 (exB := [(236, 8), (240, 8), (241, 8), (242, 8), (243, 8)]) rfl (by decide) (by decide)
      lf.S) _ hj
  have h232 : G' 232 = g 232 := gOf_of_sv (hg (232, .var 232) (by simp)) _
  have h233 : G' 233 = g 233 := gOf_of_sv (hg (233, .var 233) (by simp)) _
  have h235 : G' 235 = BitVec.ofNat 64 (cell4 a (g 233).toNat).count :=
    (gOf_of_sv (hg (235, .load rN 24 4) (by simp)) _).trans hcount
  have h238 : G' 238 = BitVec.ofNat 64 ((cell4 a (g 233).toNat).word.limb 0).lane.toNat :=
    (gOf_of_sv (hg (238, .load rN 0 8) (by simp)) _).trans (hlimb 0 (by decide))
  have h239 : G' 239 = BitVec.ofNat 64 ((cell4 a (g 233).toNat).word.limb 1).lane.toNat :=
    (gOf_of_sv (hg (239, .load rN 8 8) (by simp)) _).trans (hlimb 1 (by decide))
  have h237 : G' 237 = BitVec.ofNat 64 ((cell4 a (g 233).toNat).word.limb 2).lane.toNat :=
    (gOf_of_sv (hg (237, .load rN 16 8) (by simp)) _).trans (hlimb 2 (by decide))
  -- the new regions' bases, by `cG4`'s aliases
  have hbase : ∀ {r j : Nat}, cG4.rs[r]? = some (j, 8) → (cG4.envAt k G' st1.data).base r = G' j := by
    intro r j hr
    show ((cG4.regions G')[r]?.map (fun p : BitVec 64 × Nat => p.1)).getD 0 = _
    rw [Cut.regions_get, hr]
    rfl
  have hidx : ∀ {x y r j : Nat}, (idx8 (.var x) (.var y), r, (0 : Int)) ∈ cG4.aliases → rN ≤ r →
      cG4.rs[r]? = some (j, 8) → G' j = G' x + BitVec.ofNat 64 (8 * (G' y).toNat) := by
    intro x y r j hq hr hrs
    have := alias_of_alOk (k := k) (g := g) (d := st.data) (d' := st1.data) hok.2 hq
      (by rw [show pGen cG4 = rN from rfl]; exact hr) rfl
    rw [← hG'] at this
    rw [idx8_eval, hbase hrs, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at this
    exact this.symm
  have hcnt64 : (cell4 a (g 233).toNat).count < 2 ^ 64 := by omega
  have h236 : G' 236 = g 22 + BitVec.ofNat 64 (8 * (cell4 a (g 233).toNat).count) := by
    rw [hidx (x := 22) (y := 235) (r := rN) (by decide) (Nat.le_refl _) rfl, hlow 22 (by omega), h235,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt64]
  have hW : ∀ c < 4, G' (240 + c) = g (227 + c) + BitVec.ofNat 64 (8 * (g 233).toNat) := fun c hc => by
    have hm : (idx8 (.var (227 + c)) (.var 233), rN + 1 + c, (0 : Int)) ∈ cG4.aliases ∧
        cG4.rs[rN + 1 + c]? = some (240 + c, 8) := by
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
    rw [hidx hm.1 (by omega) hm.2, hlow _ (by omega), h233]
  -- the model's blocks: `g_powers`' and the windows' buffers
  obtain ⟨hGl, -, hGmap, hGnw, hGsrc⟩ := hG
  have hGs : (cell4 a (g 233).toNat).count < (g 26).toNat := by omega
  have hGsrc' : ∀ q, InRange (g 22) (8 * (g 26).toNat) q → Src σs T sc m0 [] q := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    rcases hGsrc j hj with ho | hu
    · exact .inl ho
    · exact .inr (.inl hu)
  have hGne := gpow_ne3 hK4.1 hbuf.2.2.2.1 h5
  have hlen : ∀ c < 4, (g 233).toNat < (memWin M c).len := fun c hc => by rw [(h5 c hc).1]; exact hi
  have hWa : ∀ c < 4, g (227 + c) + BitVec.ofNat 64 (8 * (g 233).toNat) =
      M.ba.at (memWin M c).buf + BitVec.ofNat 64 (8 * ((memWin M c).off + (g 233).toNat)) := fun c hc => by
    rw [(h5 c hc).2 (Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)), BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.mul_add]
  -- the edge's regions below `rN` are the cell's cut's
  have hlow3 : ∀ {r2 : Nat} {b2 : BitVec 64} {n2 : Nat}, r2 < rN → (cG4.regions G')[r2]? = some (b2, n2) →
      (cC4.envAt k g st.data).regions[r2]? = some (b2, n2) ∧ 0 < n2 := fun hr2 hb2 =>
    region_low (A := cC4) (B := cG4) hAr rfl (fun j hj => hlow j (by omega)) hr2 hb2
  -- a new region of 8 bytes in a live block of the sources, none of S2's
  have fresh1 : ∀ {r : Nat} {b : BitVec 64} (x : BitVec 64 × Nat), r ∈ cG4.born → x ∈ σ.live →
      (∀ q, InRange x.1 x.2 q → Src σs T sc m0 [] q) →
      (x ≠ (g 98, 864) ∧ x ≠ (g 99, 648) ∧ x ≠ (g 173, 16 * nCols)) → Mapped st.data.dmem x.1 x.2 →
      NoWrap b 8 → (∀ j < 8, InRange x.1 x.2 (b + BitVec.ofNat 64 j)) →
      (∀ r2 b2 n2, rN ≤ r2 → r2 ≠ r → (cG4.regions G')[r2]? = some (b2, n2) → Apart b 8 b2 n2) →
      Mapped st1.data.dmem b 8 ∧ NoWrap b 8 ∧
      (∀ r2 b2 n2, r2 ≠ r → (cG4.regions G')[r2]? = some (b2, n2) → (r ∉ cG4.ro ∨ r2 ∉ cG4.ro) →
        Apart b 8 b2 n2) ∧
      (r ∉ cG4.born → ∀ i < 8, ¬ Out4 S σs pool wp T sc tb m0 a (b + BitVec.ofNat 64 i)) ∧
      (r ∈ cG4.born → ∀ i < 8, Out4 S σs pool wp T sc tb m0 a (b + BitVec.ofNat 64 i) ∨
        m0.dmem.get? (b + BitVec.ofNat 64 i) = none) := by
    intro r b x hborn hx hsrc hne hmap hnw hin hnew
    refine ⟨fun j hj => hkept _ (mapped_of_in hmap hin j hj), hnw, fun r2 b2 n2 hne2 hb2 _ => ?_,
      fun hnb => absurd hborn hnb, fun _ i hi => out_of_src h hS8 (hsrc _ (hin i hi))⟩
    rcases Nat.lt_or_ge r2 rN with hr2 | hr2
    · obtain ⟨hb2e, hpos⟩ := hlow3 hr2 hb2
      refine apart_of_bytes (by decide) hpos hnw (hA.wf.noWrap r2 _ _ hb2e) fun q h1 h2 => ?_
      obtain ⟨i, hi, rfl⟩ := inRange_eq h2
      obtain ⟨j, hj, hje⟩ := inRange_eq h1
      exact live_off3X h hS8 hA hAr rfl hg3 h83 h87 h165 hla hb3 hx hsrc hne hr2 hb2e hi (by rw [hje]; exact hin j hj)
    · exact hnew r2 b2 n2 hr2 hne2 hb2
  -- the new regions: the entry's (in `g_powers`' buffer) and the slots (in the windows' buffers)
  have hGin := slot4_in hGnw hGs
  have hWin : ∀ c < 4, NoWrap (g (227 + c) + BitVec.ofNat 64 (8 * (g 233).toNat)) 8 ∧
      ∀ j < 8, InRange (M.ba.at (memWin M c).buf) (8 * (memBuf4 M a (g 233).toNat).len (memWin M c).buf)
        (g (227 + c) + BitVec.ofNat 64 (8 * (g 233).toNat) + BitVec.ofNat 64 j) := fun c hc => by
    obtain ⟨hs, hf, -, -⟩ := hbuf.slot hc (hlen c hc)
    rw [hWa c hc]
    exact slot4_in hf.1.2.2.2.1 hs
  have apEW : ∀ c < 4, ∀ q, InRange (g 22 + BitVec.ofNat 64 (8 * (cell4 a (g 233).toNat).count)) 8 q →
      InRange (g (227 + c) + BitVec.ofNat 64 (8 * (g 233).toNat)) 8 q → False := by
    intro c hc q h1 h2
    obtain ⟨-, hf, hneg, -⟩ := hbuf.slot hc (hlen c hc)
    obtain ⟨i1, hi1, rfl⟩ := inRange_eq h1
    obtain ⟨i2, hi2, he2⟩ := inRange_eq h2
    exact live_apart hla hGl hf.1.1 (fun e => hneg e.symm) (hGin.2 i1 hi1) (by rw [he2]; exact (hWin c hc).2 i2 hi2)
  have apWW : ∀ c < 4, ∀ c' < 4, c ≠ c' → ∀ q, InRange (g (227 + c) + BitVec.ofNat 64 (8 * (g 233).toNat)) 8 q →
      InRange (g (227 + c') + BitVec.ofNat 64 (8 * (g 233).toNat)) 8 q → False := by
    intro c hc c' hc' hne q h1 h2
    rw [hWa c hc] at h1
    rw [hWa c' hc'] at h2
    have hap := link4_lowApart hL hpl (show c < 5 by omega) (show c' < 5 by omega) hne
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hlen c hc)))
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hlen c' hc')))
    exact hbuf.slots_disjoint hc hc' hap (hlen c hc) (hlen c' hc') h1 h2
  have hnewReg : ∀ {r2 : Nat} {b2 : BitVec 64} {n2 : Nat}, rN ≤ r2 → (cG4.regions G')[r2]? = some (b2, n2) →
      (r2 = rN ∧ b2 = g 22 + BitVec.ofNat 64 (8 * (cell4 a (g 233).toNat).count) ∧ n2 = 8) ∨
      ∃ c < 4, r2 = rN + 1 + c ∧ b2 = g (227 + c) + BitVec.ofNat 64 (8 * (g 233).toNat) ∧ n2 = 8 := by
    intro r2 b2 n2 hr2 hb2
    obtain ⟨t, rfl⟩ : ∃ t, r2 = rN + t := ⟨r2 - rN, by omega⟩
    have get : ∀ {j : Nat}, cG4.rs[rN + t]? = some (j, 8) → G' j = b2 ∧ 8 = n2 := fun hj => by
      rw [Cut.regions_get, hj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
      exact hb2
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t by omega) with rfl | rfl | rfl | rfl | rfl | ht
    · obtain ⟨rfl, rfl⟩ := get rfl
      exact .inl ⟨rfl, h236, rfl⟩
    · obtain ⟨rfl, rfl⟩ := get rfl
      exact .inr ⟨0, by decide, rfl, hW 0 (by decide), rfl⟩
    · obtain ⟨rfl, rfl⟩ := get rfl
      exact .inr ⟨1, by decide, rfl, hW 1 (by decide), rfl⟩
    · obtain ⟨rfl, rfl⟩ := get rfl
      exact .inr ⟨2, by decide, rfl, hW 2 (by decide), rfl⟩
    · obtain ⟨rfl, rfl⟩ := get rfl
      exact .inr ⟨3, by decide, rfl, hW 3 (by decide), rfl⟩
    · rw [Cut.regions_get, List.getElem?_eq_none (by rw [show cG4.rs.length = rN + 5 from rfl]; omega)] at hb2
      cases hb2
  have hfr : Fresh2 m0 st1.data (Out4 S σs pool wp T sc tb m0 a) cG4 G' (pGen cG4) := by
    intro r hr b n hb
    rcases hnewReg hr hb with ⟨rfl, rfl, rfl⟩ | ⟨c, hc, rfl, rfl, rfl⟩
    · refine fresh1 _ (by decide) hGl hGsrc' hGne hGmap hGin.1 hGin.2 fun r2 b2 n2 hr2 hne hb2 => ?_
      rcases hnewReg hr2 hb2 with ⟨rfl, -, -⟩ | ⟨c', hc', -, rfl, rfl⟩
      · exact absurd rfl hne
      · exact apart_of_bytes (by decide) (by decide) hGin.1 (hWin c' hc').1 (apEW c' hc')
    · obtain ⟨-, hf, -, hmem⟩ := hbuf.slot hc (hlen c hc)
      refine fresh1 _ (by rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> decide)
        hf.1.1 (fun q hq => src_fresh hf hq) (hbuf.ne3 hmem (hf.2.1)) hf.1.2.2.1 (hWin c hc).1 (hWin c hc).2
        fun r2 b2 n2 hr2 hne hb2 => ?_
      rcases hnewReg hr2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨c', hc', rfl, rfl, rfl⟩
      · exact apart_of_bytes (by decide) (by decide) (hWin c hc).1 hGin.1 fun q h1 h2 => apEW c hc q h2 h1
      · exact apart_of_bytes (by decide) (by decide) (hWin c hc).1 (hWin c' hc').1
          (apWW c hc c' hc' fun e => hne (by rw [e]))
  -- the edge's aliases at its new regions
  have halB : ∀ q ∈ [(idx8 (.var 22) (.var 235), rN, (0 : Int)), (idx8 (.var 227) (.var 233), rN + 1, 0),
      (idx8 (.var 228) (.var 233), rN + 2, 0), (idx8 (.var 229) (.var 233), rN + 3, 0),
      (idx8 (.var 230) (.var 233), rN + 4, 0)], q.1.eval (cG4.envAt k G' st1.data) =
        (cG4.envAt k G' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    have hq' : q ∈ cG4.aliases := List.mem_append_right c3.aliases hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact alias_of_alOk (k := k) (g := g) (d := st.data) (d' := st1.data) hok.2 hq' (by decide) rfl
  refine .done _ ⟨_, ?_, h233⟩
  refine edgeSmall4 h hS8 hRO (B := cG4) (exA := [(234, 32)])
    (exB := [(236, 8), (240, 8), (241, 8), (242, 8), (243, 8)]) (alA := []) (rexA := [rN]) hAr hAa rfl hAo hrex
    rfl rfl rfl (by decide) rfl hA' hm hpc hok.1 hw hfr halB (P' := PG4 R₂ σs T sc pool wp k tb m0 M a)
    fun hP' hK' => ?_
  simp only [PG4, PL4]
  rw [← hG', h233, h232, h235, h238, h239, h237, h236, hlow 22 (by omega)]
  exact ⟨⟨⟨hP', hK', Win5.congr (fun c hc => hlow (227 + c) (by omega)) h5, hlt⟩, hi, hpg⟩, rfl, rfl, rfl, rfl,
    rfl, fun c hc => by rw [hW c hc, hlow (227 + c) (by omega)]⟩

end

end

end ProverAsm.Layout.X64.Build
