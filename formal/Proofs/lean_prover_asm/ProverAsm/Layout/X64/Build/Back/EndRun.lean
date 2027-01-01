module

public import ProverAsm.Layout.X64.Build.Fences
public import ProverAsm.Layout.X64.Build.Back.EndOwn
public import ProverAsm.Layout.X64.Build.Back.EndRet
public import ProverAsm.Layout.X64.Build.Back.EndWalks

/-!
# The build's end (S6), 2581 to 2656 (x86-64)

- `win_step`, `gp_step`, `mv_step`: the build's own blocks go back, the `Witness` is written, the execution moves.
- `pages_next`, `page_step`, `pages_run`: the pages' loop. `ur_step`, `last_step`: the unconstrained reads' buffer, the
stop.
- `end_2624`: from the facts after the bytecode counters to the execution's move. `run_2624`: **from there to the
build's
result**, for a memory of `2^κ` cells.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

public section

section
variable [Kraken.Labels] {A : Cut2} {n : Nat} {lim : List (Nat × Nat × Nat)} {lf : Leaf} {t : Tgt}

omit [Kraken.Labels] in
/-- A leaf that branches to `t`'s cut. -/
theorem leaf_at (ht0 : tgtF t.e.B.i = some t) (hs0 : lf.stop = .at t.e.B.i) (hlf : LeafIs A lim false tgtF lf) :
    edgeT A lim t lf.S = true := by
  rcases hlf with ⟨_, _, _, hp, _⟩ | ⟨t', h, ht, hok⟩ | ⟨t', l, h, _⟩
  · cases hp
  · rw [← Stop.at.inj (hs0.symm.trans h), ht0] at ht
    obtain rfl := Option.some.inj ht
    exact hok
  · rcases h with h | h <;> (rw [hs0] at h; cases h)

omit [Kraken.Labels] in
/-- A leaf that calls `free` and returns to `t`'s cut. -/
theorem leaf_free (ht0 : tgtF t.e.B.i = some t) {x : Sym} (hf : isFree t.e.B.i x lf = true) (hlf : LeafIs A lim false
    tgtF lf) :
    (lf.stop = .call "free" t.e.B.i ∨ lf.stop = .callAt (.label "free") t.e.B.i) ∧ callT A lim t lf.S = true ∧
    lf.S.reg .rsp = some (.ptr 0 0) ∧
      lf.S.reg .rdi = some x := by
  unfold isFree at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨hs, h1⟩, h2⟩ := hf
  refine ⟨hs, ?_, h1, h2⟩
  rcases hlf with ⟨_, h, _, _, _⟩ | ⟨t', h, _, _⟩ | ⟨t', l, h, _, ht, _, hok⟩
  · rcases hs with hs | hs <;> (rw [hs] at h; cases h)
  · rcases hs with hs | hs <;> (rw [hs] at h; cases h)
  · have e : t.e.B.i = t'.e.B.i := by
      rcases hs with hs | hs <;> rcases h with h | h <;> rw [hs] at h <;>
        first | exact (Stop.call.inj h).2 | exact (Stop.callAt.inj h).2 | cases h
    rw [← e, ht0] at ht
    obtain rfl := Option.some.inj ht
    exact hok

omit [Kraken.Labels] in
/-- `oldTo` at a `free`. -/
theorem old_free (ho : oldTo n A tgtF lf = true) (ht0 : tgtF t.e.B.i = some t)
    (hs : lf.stop = .call "free" t.e.B.i ∨ lf.stop = .callAt (.label "free") t.e.B.i) :
    t.e.B.rs.length ≤ pB (σB t.e lf.S) (exOf t.e.res t.e.resM) A t.e.B ∧ ∀ q ∈ σB t.e lf.S, n ≤ q.1 :=
  oldTo_spec ho (.inr (hs.imp (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩)) ht0

theorem isZ_eval {E : Env} {v m : Nat} (hv : E.vars v = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) :
    (isZ v).eval E = decide (m = 0) := by
  show CmpOp.apply .eq .W64 (E.vars v) (BitVec.ofNat 64 0) = _
  rw [hv]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at this
    simpa using this
  · rintro rfl
    rfl

end

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {A : Cut2} {st : MachineState} {rem : List (BitVec 64 × Nat)}

omit [Host] in
/-- A ghost of a target, its own where the edge does not name it. -/
theorem gOf_getD [Kraken.Labels] {σ : List (Nat × Sym)} {E : Env} {j : Nat} {x : Sym} (h : (σ.lookup j).getD (.var j) =
    x) : gOf σ E j = x.eval E :=
    by
  cases hc : σ.lookup j with
  | none => rw [hc] at h; exact (gOf_none hc).trans (h ▸ rfl)
  | some y => rw [hc] at h; exact (gOf_some (beq_iff_eq.2 hc)).trans (h ▸ rfl)

/-- The last walks start near 2656, and 2656 is a cut of theirs. -/
instance fenceF : FenceAt 2656 code jt cutsF := ⟨[2656], by decide +kernel, code_noInd⟩

/-- **The windows' `free`** (2585). -/
theorem win_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr)
    {t : Nat} (ht : t < 2) (hA : AtT cd m0 (c2581F t) (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 ownL) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtT cd m0 c2586 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun g ↦
        [gbOf g]) g' st') st := by
  refine AtT.walkB hp hA (win_ok t ht) hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  simp only [chkW, Bool.and_eq_true] at hc
  obtain ⟨ho, hf⟩ := hc
  obtain ⟨hs, hok, h1, h2⟩ := leaf_free (t := { e := { B := c2586, call := some "free" } }) rfl hf hlf
  obtain ⟨o1, o2⟩ := old_free (t := { e := { B := c2586, call := some "free" } }) ho rfl hs
  refine (own_free (B := c2586) (y := (g 173, 16 * nCols)) (ys := [gbOf g]) h hSr hfree (hA.imp hA.p) rfl rfl hs hok h1
      o1 o2 hl
    (hl.1.regs _ _ h2) (by show 0 < 16 * nCols; decide)).mono fun st2 ⟨g', hA'⟩ ↦ ⟨g', hA'.imp ?_⟩
  obtain ⟨⟨fr, l, σ, x1, x2⟩, he⟩ := hA'.p
  refine ⟨fr, l, σ, x1, ?_⟩
  have : gbOf g' = gbOf g := by unfold gbOf; rw [he 22 (by decide), he 26 (by decide)]
  dsimp only
  rw [this]
  exact x2

/-- **The `Witness` and `g_powers`' buffer's `free`** (2586 to 2624). -/
theorem gp_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr)
    (hA : AtT cd m0 c2586 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun g ↦ [gbOf g]) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtT cd m0 c2624 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun _ ↦
        [])
        g' st') st := by
  have hA1 : AtT cd m0 c2586 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun _ ↦ [gbOf g]) g st := hA.imp hA.p
  refine AtT.walkB hp hA gp_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  simp only [chkG, optFree, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨ho, ⟨hf, hz⟩ | ⟨hs, -⟩⟩ := hc
  · obtain ⟨hs, hok, h1, h2⟩ := leaf_free (t := { e := { B := c2624, call := some "free" } }) rfl hf hlf
    obtain ⟨o1, o2⟩ := old_free (t := { e := { B := c2624, call := some "free" } }) ho rfl hs
    have hz := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hz)
    rw [isZ_eval (m := (g 26).toNat) (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl) (g 26).isLt,
        decide_eq_false_iff_not] at hz
    exact (own_free (B := c2624) (y := gbOf g) (ys := []) h hSr hfree hA1 rfl rfl hs hok h1 o1 o2 hl (hl.1.regs _ _ h2)
      (by show 0 < 8 * _; omega)).mono fun st2 ⟨g', hA'⟩ ↦ ⟨g', hA'.imp hA'.p.1⟩
  · have hs := beq_iff_eq.1 hs
    obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2624, call := some "free" } }) ho (.inl hs) rfl
    exact .done _ (own_edge h (by omega) hA1 rfl (t := { e := { B := c2624, call := some "free" } }) rfl rfl hs
      (leaf_at (t := { e := { B := c2624, call := some "free" } }) rfl hs hlf) o1 o2 hl)

/-- **The execution's move** (2624 to 2632). -/
theorem mv_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hcpy : MemcpySpec rt Sr)
    (hA : AtT cd m0 c2624 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun _ ↦ []) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtT cd m0 c2632 (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 (remL a))
        g'
        st') st := by
  refine AtT.walkB hp hA mv_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  simp only [chkM, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨ho, hs⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  have hs := beq_iff_eq.1 hs
  have hok : callT c2624 limF tgtM lf.S = true := by
    rcases hlf with ⟨_, h, _, _, _⟩ | ⟨t', h, _, _⟩ | ⟨t', l, h, hr, ht, _, hok⟩
    · rw [hs] at h; cases h
    · rw [hs] at h; cases h
    · rw [show t'.e.B.i = 2632 from hr] at ht
      obtain rfl := Option.some.inj ht
      exact hok
  obtain ⟨o1, o2⟩ := oldTo_spec (t := tgtM) ho (.inr (.inl ⟨_, hs⟩)) rfl
  exact move_call h hSr hcpy hA hs hok (beq_iff_eq.1 h1) (beq_iff_eq.1 h2) (beq_iff_eq.1 h3) (beq_iff_eq.1 h4) h5 o2 o1
      hl

/-! ## The start's blocks -/

/-- What is left after the pages from `i` on are back. -/
@[expose] def remP (a : BuildArgs) (i : Nat) : List (BitVec 64 × Nat) := (pagesL a).drop i ++ (vecL a ++ urL a)

omit [Host] in
theorem remP_step {i : Nat} (hi : i < a.mem.pages.size) : remP a i = (a.pages i, 32 * 2 ^ 16) :: remP a (i + 1) := by
  have hl : i < (pagesL a).length := by simpa [pagesL] using hi
  unfold remP
  rw [List.drop_eq_getElem_cons hl]
  simp [pagesL]

omit [Host] in
theorem remP_end {i : Nat} (hi : a.mem.pages.size ≤ i) : remP a i = vecL a ++ urL a := by
  unfold remP
  rw [List.drop_eq_nil_of_le (by simpa [pagesL] using hi)]
  rfl

/-- The numbers of `ExW` are 64-bit. -/
theorem args_lt (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) :
    a.pagesCap < 2 ^ 64 ∧ a.urCap < 2 ^ 64 ∧ a.mem.pages.size ≤ a.pagesCap ∧ a.mem.pages.size < 2 ^ 63 := by
  obtain ⟨⟨-, -, ⟨cap, c1, -, -, c4, c5, -⟩, -⟩, e2, e3, -⟩ := h.args.1
  have e : cap = a.pagesCap := (ProverAsm.Bus.X64.wordAt_of_usizeAt c1).2.symm.trans
      (ProverAsm.Bus.X64.wordAt_of_usizeAt e2).2
  exact ⟨e2.1, e3.1, by omega, by omega⟩

/-- **A `free` unless the capacity is zero**, to the cut `B`. -/
theorem opt_step (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr) {B : Cut2}
    (ht : tgtF B.i = some { e := { B := B, call := some "free" } }) {v p c k : Nat} {b : BitVec 64} (hc64 : c < 2 ^ 64)
    (hA : AtT cd m0 A (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 ((if c = 0 then [] else [(b, k * c)]) ++ rem)) g st)
    (hAr : A.rs = rsF) (hAl : A.labels = labs1) (hv : g v = BitVec.ofNat 64 c) (hb : g p = b) {lf : Leaf}
    {st1 : MachineState}
    (ho : oldTo 272 A tgtF lf = true) (hf : optFree B.i v (.var p) lf = true) (hlf : LeafIs A limZ false tgtF lf)
      (hl : lf.Holds (A.envAt cd g st.data) cd st1) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtT cd m0 B (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 rem) g' st2)
        st1 := by
  have h0 : A.rs[0]? = some (17, 2888 + 8) := by rw [hAr]; rfl
  simp only [optFree, Bool.or_eq_true, Bool.and_eq_true] at hf
  rcases hf with ⟨hf, hz⟩ | ⟨hs, hz⟩
  · have hz := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hz)
    rw [isZ_eval (m := c) hv hc64, decide_eq_false_iff_not] at hz
    rw [ite_eq_right hz] at hA
    obtain ⟨hs, hok, h1, h2⟩ := leaf_free (t := { e := { B := B, call := some "free" } }) ht hf hlf
    obtain ⟨o1, o2⟩ := old_free (t := { e := { B := B, call := some "free" } }) ho ht hs
    refine (rem_free (y := (b, k * c)) h hSr hfree hA (rest := []) (hAr.trans (List.append_nil _).symm) hAl hA.p hs hok
        h1 o1 o2 hl
      ((hl.1.regs _ _ h2).trans hb) fun r b n hr h23 ↦ ?_).mono fun st2 ⟨g', hA'⟩ ↦ ⟨g', hA'.imp hA'.p.1⟩
    have hr' : (A.regions g)[r]? = some (b, n) := hr
    rw [Cut.regions_get, List.getElem?_eq_none (show A.rs.length ≤ r by rw [hAr]; exact h23)] at hr'
    cases hr'
  · have hz := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hz)
    rw [isZ_eval (m := c) hv hc64, decide_eq_true_eq] at hz
    rw [ite_eq_left hz] at hA
    have hs := beq_iff_eq.1 hs
    obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := B, call := some "free" } }) ho (.inl hs) ht
    exact .done _ ⟨_, end_edge (t := { e := { B := B, call := some "free" } }) h (by omega) hA h0 hA.p rfl hs
      (leaf_at (t := { e := { B := B, call := some "free" } }) ht hs hlf) o2 hl (fun _ ↦ fresh2_none o1) fun _ hq ↦
          absurd hq List.not_mem_nil⟩

/-- **The pages' loop's head** at page `i`: the pages from `i` on, their `Vec`'s and the reads' buffers are still to
give back. -/
@[expose] def PgP (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec
    64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
  (tb : BitVec 64)
    (m0 : MachineData) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  EndM Q rt S σ0 T pool wp cell sc a cd tb m0 (remP a i) g d ∧ i < a.mem.pages.size ∧ g 272 = BitVec.ofNat 64 i ∧
    g 273 = a.pagesBuf + BitVec.ofNat 64 (8 * i)

/-- The place of page `i`'s address, in the pages' `Vec`'s block. -/
theorem page_word (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {i : Nat}
    (hi : i < a.mem.pages.size)
    {d : MachineData} (H : EndM Q rt S σ0 T pool wp cell sc a cd tb m0 (remP a i) g d) :
    (a.pagesBuf, 8 * a.pagesCap) ∈ remP a (i + 1) ∧ (∀ j < 8, InRange a.pagesBuf (8 * a.pagesCap)
    (a.pagesBuf + BitVec.ofNat 64 (8 * i + j))) ∧
      WordAt d.dmem (a.pagesBuf + BitVec.ofNat 64 (8 * i)) 8 (a.pages i).toNat := by
  obtain ⟨-, -, hle, -⟩ := args_lt h
  have hm : (a.pagesBuf, 8 * a.pagesCap) ∈ remP a (i + 1) := by
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    unfold vecL
    rw [ite_eq_right (by omega)]
    exact List.mem_singleton_self _
  have hin : ∀ j < 8, InRange a.pagesBuf (8 * a.pagesCap) (a.pagesBuf + BitVec.ofNat 64 (8 * i + j)) := fun j hj ↦
      inR _ (by omega)
  refine ⟨hm, hin, ?_⟩
  obtain ⟨fr, l, σ, hp, HE, -, -⟩ := H
  obtain ⟨-, f2, -⟩ := rem_facts h hp
  have hm' : (a.pagesBuf, 8 * a.pagesCap) ∈ remP a i := by rw [remP_step hi]; exact List.mem_cons_of_mem _ hm
  obtain ⟨g1, g2⟩ := f2 _ hm'
  have hw := (h.args.1.1.2.2.2.2 i hi).2.1
  refine (ProverAsm.Bus.X64.wordAt_of_usizeAt hw).of_agree fun j hj ↦ ?_
  rw [off, add_ofNat_add]
  exact arg_same h hS8 HE.past (List.mem_append_left _ (List.mem_append_right _ g1)) (hin j hj)
    (BarFix.mapped (h.rtPre.2.2.1.2.2 _ (taken_live h g1)).1 (hin j hj)) (g2 _ (hin j hj))
    (S3.taken_byte h hS8 ⟨_, g1, hin j hj⟩).2.2.2.1

/-- **To the pages' loop at `i`, or past it.** -/
theorem pages_next (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr)
    {i : Nat} (_hi : i ≤ a.mem.pages.size) (hA : AtT cd m0 A (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 (remP a i)) g
    st)
    (hAr : A.rs = rsF) (hAl : A.labels = labs1) {e : SBool × Bool} {x : Sym} (hw : walkT A cutsF limZ false tgtF
    (chkN A e x) A.i A.S = true)
    (hx : x.eval (A.envAt cd g st.data) = BitVec.ofNat 64 i) (he : e.1.eval (A.envAt cd g st.data) =
    (e.2 == decide (i < a.mem.pages.size)))
    (hi : A.i ∉ fenceF.B := by decide +kernel) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtT cd m0 c2639 (PgP Q rt S σ0 T pool wp cell sc a cd tb m0 i) g' st')
        ∨
      ∃ g', AtT cd m0 c2650 (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 (urL a)) g' st') st := by
  have hS8 : 8 ≤ S := by omega
  have h0 : A.rs[0]? = some (17, 2888 + 8) := by rw [hAr]; rfl
  obtain ⟨n1, -, n3, n4⟩ := args_lt h
  have hE := hA.p
  obtain ⟨_, _, _, _, _, hW, -⟩ := id hE
  refine AtT.walkB (hi := hi) hp hA hw hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  simp only [chkN, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨hs, hz⟩, hc⟩ | ⟨⟨hz, ho⟩, hf⟩
  · have hz := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hz)
    have hlt : i < a.mem.pages.size := by
      rw [he] at hz
      cases h2 : e.2 <;> rw [h2] at hz <;> simpa using hz
    let t : Tgt := { e := { B := c2639, extra := fun S ↦ [(273, pgAt ((S.reg .r15).getD (.lit 0)))] }, na :=
        [(pgS, 23, 0)] }
    have ht : tgtF 2639 = some t := rfl
    rw [ht] at hc
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    have hs := beq_iff_eq.1 hs
    have hok := leaf_at (t := t) ht hs hlf
    have g272 : gOf (σB t.e lf.S) (A.envAt cd g st.data) 272 = BitVec.ofNat 64 i := (gOf_getD c3).trans hx
    have g265 : gOf (σB t.e lf.S) (A.envAt cd g st.data) 265 = a.pagesBuf := (gOf_low c2 _ (by decide)).trans hW.buf
    have g273 : gOf (σB t.e lf.S) (A.envAt cd g st.data) 273 = a.pagesBuf + BitVec.ofNat 64 (8 * i) := by
      refine (gOf_some (beq_iff_eq.2 c4)).trans ?_
      show g 265 + x.eval (A.envAt cd g st.data) * BitVec.ofNat 64 8 = _
      rw [hW.buf, hx, ← BitVec.ofNat_mul, Nat.mul_comm]
    obtain ⟨w1, w2, w3⟩ := page_word h hS8 hlt hE
    have ht1 : (a.pagesBuf, 8 * a.pagesCap) ∈ a.taken := by
      obtain ⟨_, _, _, hp, -⟩ := hE
      exact ((rem_facts h hp).2.1 _ (by rw [remP_step hlt]; exact List.mem_cons_of_mem _ w1)).1
    have hnw := (h.rtPre.2.2.1.2.2 _ (taken_live h ht1)).2.1
    simp only at hnw
    unfold NoWrap at hnw
    have hb8 : (a.pagesBuf + BitVec.ofNat 64 (8 * i)).toNat = a.pagesBuf.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
    have hfr : Kept st.data.dmem st'.data.dmem → Fresh2 m0 st'.data (fun _ ↦ True) t.e.B
        (gOf (σB t.e lf.S) (A.envAt cd g st.data))
      (pB (σB t.e lf.S) [] A t.e.B) := by
      intro hk r hr b n hb
      rw [c1] at hr
      have hr23 : r = 23 := by
        rw [Cut.regions_get] at hb
        rcases Nat.lt_or_ge r 24 with h | h
        · omega
        · rw [List.getElem?_eq_none (show c2639.rs.length ≤ r from h)] at hb
          cases hb
      subst hr23
      obtain ⟨rfl, rfl⟩ : gOf (σB t.e lf.S) (A.envAt cd g st.data) 273 = b ∧ 8 = n := by
        rw [Cut.regions_get] at hb
        exact Prod.mk.inj (Option.some.inj hb)
      rw [g273]
      refine ⟨fun j hj ↦ hk _ ?_, by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 hro ↦ ?_, fun hx ↦ absurd (by decide)
          hx, fun _ _ _ ↦ .inl trivial⟩
      · exact w3.1 j hj
      · have hr2 : r2 ∈ [0, 4, 20, 21] := by
          have : ∀ r2 < 24, r2 ≠ 23 → r2 ∉ c2639.ro → r2 ∈ [0, 4, 20, 21] := by decide +kernel
          have h23 : 23 ∈ c2639.ro := by decide +kernel
          refine this r2 ?_ hne (hro.resolve_left fun hx ↦ hx h23)
          rw [Cut.regions_get] at hb2
          rcases Nat.lt_or_ge r2 24 with h | h
          · exact h
          · rw [List.getElem?_eq_none (show c2639.rs.length ≤ r2 from h)] at hb2
            cases hb2
        have old : ∀ j < 272, gOf (σB t.e lf.S) (A.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low c2 _ hj
        have byt : ∀ j < 8, InRegions a.taken (a.pagesBuf + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := fun j hj ↦
          ⟨_, ht1, by rw [add_ofNat_add]; exact w2 j hj⟩
        obtain ⟨_, _, _, -, HE, -⟩ := hE
        have e17' : g 17 = Fragment.fragBase m0 := by
          have := Fragment.region0 hA h0 st.data
          change (A.regions g)[0]? = _ at this
          rw [Cut.regions_get, h0] at this
          exact congrArg Prod.fst (Option.some.inj this)
        obtain ⟨wins, b', ba, -, -, e3⟩ := HE.ex
        have own : ∀ {y : BitVec 64 × Nat}, y ∈ blocksW g ba (bcF a (winsB a wins) b') → ∀ j < 8,
            ¬ InRange y.1 y.2 (a.pagesBuf + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := fun hy j hj hin ↦
          (S3.taken_byte h hS8 (byt j hj)).2.2.2.2 (e3.byte (List.mem_append_right _ hy) hin).2.1
        rw [Cut.regions_get] at hb2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr2
        rcases hr2 with rfl | rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
        · refine Or.symm (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin ↦ ?_)
          refine (S3.taken_byte h hS8 (byt j hj)).2.2.1 ?_
          have e17 : gOf (σB t.e lf.S) (A.envAt cd g st.data) 17 = Fragment.fragBase m0 :=
            (old 17 (by decide)).trans e17'
          rw [e17] at hin
          exact hin
        · refine Or.symm (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin ↦ ?_)
          rw [old 56 (by decide), HE.base.2.2.2.1] at hin
          exact (S3.taken_byte h hS8 (byt j hj)).2.2.2.1 hin
        · refine Or.symm (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin ↦ ?_)
          rw [old 98 (by decide)] at hin
          exact own (y := (g 98, 864)) List.mem_cons_self j hj hin
        · refine Or.symm (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin ↦ ?_)
          rw [old 99 (by decide)] at hin
          exact own (y := (g 99, 648)) (List.mem_cons_of_mem _ List.mem_cons_self) j hj hin
    have E2 := end_edge (t := t) h hS8 hA h0 hE rfl hs hok c2 hl hfr fun q hq ↦ by
      obtain rfl := List.mem_singleton.1 hq
      show gOf (σB t.e lf.S) (A.envAt cd g st.data) 265 + gOf (σB t.e lf.S) (A.envAt cd g st.data) 272 * BitVec.ofNat 64
          8 =
        gOf (σB t.e lf.S) (A.envAt cd g st.data) 273 + BitVec.ofInt 64 0
      rw [g265, g272, g273, ← BitVec.ofNat_mul, Nat.mul_comm]
      exact (BitVec.add_zero _).symm
    exact .done _ (.inl ⟨_, E2.imp ⟨E2.p, hlt, g272, g273⟩⟩)
  · have hz := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hz)
    have hge : a.mem.pages.size ≤ i := by
      rw [he] at hz
      cases h2 : e.2 <;> rw [h2] at hz <;> simpa using hz
    rw [remP_end hge] at hA
    refine (opt_step h hSr hfree (B := c2650) (c := a.pagesCap) (k := 8) (b := a.pagesBuf) rfl n1 hA hAr hAl hW.cap
        hW.buf ho hf hlf hl).mono
      fun _ hx ↦ .inr hx

/-- **A page's `free`.** -/
theorem page_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr)
    {i : Nat} (hA : AtT cd m0 c2639 (PgP Q rt S σ0 T pool wp cell sc a cd tb m0 i) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtT cd m0 c2643 (fun g d ↦ EndM Q rt S σ0 T pool wp cell sc a cd tb m0
        (remP a (i + 1)) g d ∧
      g 272 = BitVec.ofNat 64 (i + 1)) g' st') st := by
  obtain ⟨H, hi, g272, g273⟩ := hA.p
  obtain ⟨w1, w2, w3⟩ := page_word h (by omega) hi H
  refine AtT.walkB hp hA pgi_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  simp only [chkI, Bool.and_eq_true] at hc
  obtain ⟨⟨ho, hf⟩, h72⟩ := hc
  obtain ⟨hs, hok, h1, h2⟩ := leaf_free (t := { e := { B := c2643, call := some "free" } }) rfl hf hlf
  obtain ⟨o1, o2⟩ := old_free (t := { e := { B := c2643, call := some "free" } }) ho rfl hs
  rw [remP_step hi] at H
  have hrdi : reg st'.data .rdi = a.pages i := by
    refine (hl.1.regs _ _ h2).trans ?_
    refine (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (v := (a.pages i).toNat) ?_).trans (by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    show WordAt st.data.dmem (g 273 + BitVec.ofNat 64 0) 8 _
    rw [g273]
    exact (show ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x from fun x ↦ BitVec.add_zero x) _ ▸ w3
  refine (rem_free (B := c2643) h hSr hfree (hA.imp H) (rest := [(273, 8)]) rfl rfl H hs hok h1 o1 o2 hl hrdi fun r b n
      hr h23 j hj ↦ ?_).mono
    fun st2 ⟨g', hA'⟩ ↦ ⟨g', hA'.imp ⟨hA'.p.1, ?_⟩⟩
  · have hr' : (c2639.regions g)[r]? = some (b, n) := hr
    rw [Cut.regions_get] at hr'
    have hr23 : r = 23 := by
      rcases Nat.lt_or_ge r 24 with h | h
      · omega
      · rw [List.getElem?_eq_none (show c2639.rs.length ≤ r from h)] at hr'
        cases hr'
    subst hr23
    obtain ⟨rfl, rfl⟩ : g 273 = b ∧ 8 = n := Prod.mk.inj (Option.some.inj hr')
    rw [g273, add_ofNat_add]
    exact ⟨_, w1, w2 j hj⟩
  · rw [hA'.p.2, gOf_some h72]
    show g 272 + BitVec.ofNat 64 1 = _
    rw [g272, ← BitVec.ofNat_add]

omit [Host] in
theorem size_eq {i n : Nat} (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) : CmpOp.apply .eq .W64 (BitVec.ofNat 64 n)
    (BitVec.ofNat 64 i) = decide (n = i) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hi] at this
  · rintro rfl
    rfl

/-- **The pages' loop** from page `i`. -/
theorem pages_run (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr) :
    ∀ (k i : Nat) (g : Nat → BitVec 64) (st : MachineState), a.mem.pages.size ≤ i + k → AtT cd m0 c2639
      (PgP Q rt S σ0 T pool wp cell sc a cd tb m0 i) g st →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtT cd m0 c2650 (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 (urL a))
          g' st') st
  | 0, i, _, _, hk, hA => absurd hA.p.2.1 (by omega)
  | k + 1, i, _, _, hk, hA => by
    have hi := hA.p.2.1
    refine (page_step hp h hSr hfree hA).bind fun st1 ⟨g1, h1⟩ ↦ ?_
    obtain ⟨-, -, -, n4⟩ := args_lt h
    have hW : ExW a g1 := by obtain ⟨_, _, _, _, _, hW, -⟩ := h1.p.1; exact hW
    refine (pages_next hp h hSr hfree (i := i + 1) hi (h1.imp h1.p.1) rfl rfl (e := morePg) (x := .var 272) pgn_ok
        h1.p.2 ?_).bind fun st2 hx ↦ ?_
    · show (!CmpOp.apply .eq .W64 (g1 266) (g1 272)) = _
      rw [hW.len, h1.p.2, size_eq (by omega) (by omega)]
      show _ = (true == _)
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq, eq_comm (a := true), decide_eq_true_eq]
      omega
    · rcases hx with ⟨g2, h2⟩ | hx
      · exact pages_run hp h hSr hfree k (i + 1) g2 st2 (by omega) h2
      · exact .done _ hx

/-- **The unconstrained reads' buffer's `free`** (2650 to 2655). -/
theorem ur_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr)
    (hA : AtT cd m0 c2650 (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 (urL a)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtT cd m0 c2655 (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 []) g'
        st')
        st := by
  obtain ⟨-, n2, -, -⟩ := args_lt h
  obtain ⟨_, _, _, _, _, hW, -⟩ := id hA.p
  refine AtT.walkB hp hA ur_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  simp only [chkU, Bool.and_eq_true] at hc
  refine opt_step h hSr hfree (B := c2655) (c := a.urCap) (k := 4) (b := a.urBuf) (rem := []) rfl n2
    (hA.imp ?_) rfl rfl hW.urCap hW.urBuf hc.1 hc.2 hlf hl
  rw [List.append_nil]
  exact hA.p

/-- **To the stop** (2655 to 2656). -/
theorem last_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hA : AtT cd m0 c2655 (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 []) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtT cd m0 c2656 (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 []) g'
        st')
        st := by
  refine AtT.walkB hp hA last_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  simp only [chkE, Bool.and_eq_true] at hc
  have hs := beq_iff_eq.1 hc.2
  obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2656 } }) hc.1 (.inl hs) rfl
  exact .done _ ⟨_, end_edge (t := { e := { B := c2656 } }) h hS8 hA rfl hA.p rfl hs
      (leaf_at (t := { e := { B := c2656 } }) rfl hs hlf) o2 hl
    (fun _ ↦ fresh2_none o1) fun _ hq ↦ absurd hq List.not_mem_nil⟩

/-- **The committed stack in the `Witness`**, the `Vec` at `1824(%rsp)`: its capacity and its length are the
length in `Q`, its buffer is the one in `Q`. The two `Vec`s after it, of the reduction's words, have capacities 36 and
27. -/
@[expose] def StackWords (Q : BitVec 64 × BitVec 64) (m : MachineData) : Prop :=
  frameWord m 1824 = Q.1.toNat ∧ frameWord m 1832 = Q.2.toNat ∧ frameWord m 1840 = Q.1.toNat ∧
    frameWord m 1848 = 36 ∧ frameWord m 1872 = 27

/-- **`StackWords` at 2656, and no two heap blocks of the `Witness` share a byte.** -/
@[expose] def StackAt (Q : BitVec 64 × BitVec 64) (m : MachineData) : Prop :=
  StackWords Q m ∧ (witnessBlocks m.dmem (frameAt m 1824)).Pairwise BlockApart

theorem end_stack (hA : AtT cd m0 c2656 (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 []) g st) :
    StackAt Q st.data := by
  have hrsp : rspOf st.data = rspOf m0 := D2.rsp_cut hA rfl (by decide +kernel)
  obtain ⟨_, _, _, -, HE, -⟩ := id hA.p
  have hQ := HE.sbuf
  have wd : ∀ {c : Nat} {v : Sym}, 8 ≤ c → (⟨0, c, 8, v⟩ : Write) ∈ c2656.words →
      frameWord st.data (c - 8) = (v.eval (c2656.envAt cd g st.data)).toNat := fun {c v} hc hw ↦ by
    have := end_word hA hc hw
    unfold frameWord
    rw [hrsp]
    exact this.2
  subst hQ
  refine ⟨⟨wd (c := 1832) (v := .var 94) (by decide) (by decide +kernel),
    wd (c := 1840) (v := .var 95) (by decide) (by decide +kernel),
    wd (c := 1848) (v := .var 94) (by decide) (by decide +kernel),
    wd (c := 1856) (v := .lit 36) (by decide) (by decide +kernel),
    wd (c := 1880) (v := .lit 27) (by decide) (by decide +kernel)⟩, ?_⟩
  rw [show frameAt st.data 1824 = frameAt m0 1824 from congrArg (off · 1824) hrsp]
  exact end_apart hA

/-- **2581 to 2624**: the windows' block and `g_powers`' go back, the `Witness` is written at `1824(%rsp)`. -/
theorem end_2624 (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr) {t : Nat} (ht : t < 2)
    (hA : AtT cd m0 (c2581 t) (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (bcF a) (freed1 a)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtT cd m0 c2624 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun _ ↦
        []) g' st') st := by
  obtain ⟨g1, h1⟩ := end_start ht hA
  exact (win_step hp h hSr hfree ht h1).bind fun _ ⟨_, h2⟩ ↦ gp_step hp h hSr hfree h2

/-- **2624 to 2656**: the execution moves to `480(%rsp)`, its pages and its two `Vec`s' buffers go back. -/
theorem run_2624 (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) {κ : Nat} (hκ : a.mem.len = 2 ^ κ)
    (hA : AtT cd m0 c2624 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun _ ↦ []) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (cd + 2656) ∧
        BuildPostRtTabs rt S σ0 T pool wp cell tb sc
        proveBuildLoc a m0 st'.data ∧ StackAt Q st'.data) st
      := by
  have hS8 : 8 ≤ S := by omega
  refine (mv_step hp h hSr hcpy hA).bind fun _ ⟨g4, h4⟩ ↦ ?_
  have tail : ∀ {st' : MachineState}, (∃ g', AtT cd m0 c2650 (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 (urL a)) g'
      st')
      →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (cd + 2656) ∧
          BuildPostRtTabs rt S σ0 T pool wp cell tb
        sc
          proveBuildLoc a m0 st'.data ∧ StackAt Q st'.data)
        st' :=
    fun ⟨_, h5⟩ ↦ (ur_step hp h hSr hfree h5).bind fun _ ⟨_, h6⟩ ↦ (last_step hp h hS8 h6).bind fun _ ⟨_, h7⟩ ↦
        .done _ ⟨h7.pc, end_post h hS8 hκ h7, end_stack h7⟩
  obtain ⟨_, _, _, _, _, hW, -⟩ := id h4.p
  obtain ⟨-, -, -, n4⟩ := args_lt h
  have e0 : remP a 0 = remL a := by unfold remP remL; rw [List.drop_zero, List.append_assoc]
  refine (pages_next hp h hSr hfree (i := 0) (Nat.zero_le _) (h4.imp (e0 ▸ h4.p)) rfl rfl (e := somePg) (x := .lit 0)
      pg0_ok rfl ?_).bind fun st5 hx ↦
    ?_
  · show CmpOp.apply .eq .W64 (g4 266 &&& g4 266) (BitVec.ofNat 64 0) = _
    rw [BitVec.and_self, hW.len, size_eq (by decide) (by omega)]
    show _ = (false == _)
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, eq_comm (a := false), decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  · rcases hx with ⟨g5, h5⟩ | hx
    · exact (pages_run hp h hSr hfree a.mem.pages.size 0 g5 st5 (by omega) h5).bind fun _ hx ↦ tail hx
    · exact tail hx

end

end

#guard_axioms end_2624
#guard_axioms run_2624

end ProverAsm.Layout.X64.Build.Back
