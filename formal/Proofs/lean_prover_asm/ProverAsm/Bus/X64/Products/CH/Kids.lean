module

public import ProverAsm.Bus.X64.Products.CH.Step
public import ProverAsm.Bus.X64.Products.CH.Walks
public import ProverAsm.Bus.X64.Products.BIN.Nodes

/-!
# `gkr::prove_products_with`: `CH`'s trees' children

From `ch` (after `Q`'s last round) the code reads tree `t`'s children `Vec` at `1808 + 104 t`: its
length below `4` panics (`.LBB384_1063`, the call at 8823), else RAX takes its pointer, at `CH.kid t`
(the children own region 1, read-only, in their block).

- `ChWord`: the words of the local area that `ChX` reads;
- `ChX.frame`: `CH`'s own facts across writes to the stack that miss those words;
- `PCh`: at `CH`'s cuts before the challenges, `PR` with the first `j` children sent left, `ChX`
  and `LiveOff` the own facts, the layers stored below `n - 2`;
- `pch_of_pr`: `PCh` at `0` from `R`'s facts at `ch` (`Q.PQ.toPR`);
- `ChX.len_load`: tree `t`'s children's length loads as `4`, so the panic's branch is never taken
  (`kidLen_le3`, `kidLen_lt4`);
- `to_kid`: a leaf at `CH.kid t`, the children a new region in their block.
-/

namespace ProverAsm.Bus.X64.Products.R

open ProverAsm.Bus.X64.Coarsen (load_usize)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **A word of the local area that `ChX` reads**, at offset `o`: `n - 2` (2584), the walk's point
(488 to 504), the sumcheck's point (2184 to 2200), each tree's state's first eleven words. -/
def ChWord (o : Nat) : Prop :=
  o = 2584 ∨ o = 488 ∨ o = 496 ∨ o = 504 ∨ o = 2184 ∨ o = 2192 ∨ o = 2200 ∨
    ∃ t < 3, ∃ j < 11, o = 1808 + 104 * t + 8 * j

/-- **At `CH`'s cuts before the challenges**, `j` children sent: `PR` with `chAfterKids` left, the
`ProverState` holding the sponge, the layers stored below `n - 2`, `ChX` and `LiveOff` the own facts;
and `Y`. -/
def PCh [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (n : Nat) (s : GkrState)
    (r : List E × GkrFold) (sp : Sponge) (bytes : List UInt8) (j : Nat) (Y : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ0 m0 T pool wp cell sc a (chAfterKids a n r j) sp bytes sp g d
      (fun σ g d => ChX S σ0 m0 T sc a n s r σ g d ∧ Q.LiveOff m0 S σ) (some (n - 2)) ∧ Y g d

/-- **`PCh` at `0` from `R`'s facts at `ch`**: what remains `afterRounds`, the children four each. -/
theorem pch_of_pr [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {n : Nat} {s : GkrState}
    {r : List E × GkrFold} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {d : MachineData}
    (h : PR rt S σ0 m0 T pool wp cell sc a (afterRounds a n r) sp bytes sp g d
      (fun σ g d => ChX S σ0 m0 T sc a n s r σ g d ∧ Q.LiveOff m0 S σ) (some ((g 201).toNat - 2))) :
    PCh rt S σ0 m0 T pool wp cell sc a n s r sp bytes 0 (fun _ _ => True) g d := by
  obtain ⟨σ, h1, h2, h3, h4, h5, h6, hx⟩ := h.rt
  have hn := hx.1.1
  have h4s : ∀ t, (foldT r.2 t).size = 4 := fun t => by
    obtain ⟨_, _, _, _, hsz, -⟩ := (hx.1.2.2.2.2 t).1
    exact hsz
  rw [hn] at h6
  exact ⟨{ h with rest := afterKids_zero a n r h4s ▸ h.rest, rt := ⟨σ, h1, h2, h3, h4, h5, h6, hx⟩ }, trivial⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
/-- A byte of a children's block (`ChX`'s `VecLive`, capacity `cap ≠ 0`): memory a call may change at
the entry, or a block the call may free. -/
theorem kidBlk_heap {σ : RtState} {d : MachineData} {cap p : BitVec 64}
    (hv : RL.VecLive (fun b => NewBlk σ0 m0 σ d b.1 b.2 ∨ b ∈ a.taken) σ 24 cap p) (hc : cap.toNat ≠ 0)
    {i : Nat} (hi : i < 24 * cap.toNat) :
    RtMem σ0 T sc.lines m0.dmem (p + BitVec.ofNat 64 i) ∨ InRegions (freedB a) (p + BitVec.ofNat 64 i) := by
  rcases hv with h0 | ⟨-, hn | ht⟩
  · exact absurd (by rw [h0]; rfl) hc
  · rcases (hn.2.2 i hi).1 with h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
  · exact .inr (taken_freed ⟨_, ht, inRange_add_self hi⟩)

/-- **`ChX` across writes** `R` to the stack that miss `ChX`'s words and the proof's header, under
ghosts `g'` that keep the local area's base and the layer, the blocks of the call's at `g'` blocks
of the call's at `g`. -/
theorem ChX.frame (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {n : Nat} {s : GkrState}
    {r : List E × GkrFold} {σ : RtState} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : ChX S σ0 m0 T sc a n s r σ g d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ x, R x → scratchRet m0 S x)
    (hw : ∀ o, ChWord o → ∀ i < 8, ¬R (off (g 24) o + BitVec.ofNat 64 i))
    (h24 : g' 24 = g 24) (h201 : g' 201 = g 201) (hcb : ∀ b, CallBlk T sc a g' d' b → CallBlk T sc a g d b) :
    ChX S σ0 m0 T sc a n s r σ g' d' := by
  obtain ⟨hn, h2584, ⟨c1, p1, hv1, hp1⟩, ⟨c2, p2, hv2, hp2, hp2a⟩, ht⟩ := h
  have hhdr := psHdr_not hpre (R := R) fun x h => .inl (hR x h)
  have hU : ∀ {o v}, ChWord o → UsizeAt d.dmem (off (g 24) o) v → UsizeAt d'.dmem (off (g' 24) o) v :=
    fun ho hu => by rw [h24]; exact UsizeAt.keep hu hs (hw _ ho)
  have hV : ∀ {o cap p len}, ChWord o → ChWord (o + 8) → ChWord (o + 16) → VecWords d.dmem (g 24) o cap p len →
      VecWords d'.dmem (g' 24) o cap p len := fun h0 h8 h16 hv => ⟨hU h0 hv.1, hU h8 hv.2.1, hU h16 hv.2.2⟩
  have hNB : ∀ {b : BitVec 64 × Nat}, (NewBlk σ0 m0 σ d b.1 b.2 ∨ b ∈ a.taken) →
      (NewBlk σ0 m0 σ d' b.1 b.2 ∨ b ∈ a.taken) :=
    fun hb => hb.imp_left fun ⟨hm, hnw, hb⟩ => ⟨fun i hi => hk _ (hm i hi), hnw, hb⟩
  have hVL : ∀ {sz cap p}, RL.VecLive (fun b => NewBlk σ0 m0 σ d b.1 b.2 ∨ b ∈ a.taken) σ sz cap p →
      RL.VecLive (fun b => NewBlk σ0 m0 σ d' b.1 b.2 ∨ b ∈ a.taken) σ sz cap p :=
    fun hv => hv.imp_right fun ⟨hl, hb⟩ => ⟨hl, hNB hb⟩
  refine ⟨by rw [h201]; exact hn, hU (.inl rfl) h2584,
    ⟨c1, p1, hV (by unfold ChWord; omega) (by unfold ChWord; omega) (by unfold ChWord; omega) hv1,
      PointAt.stack hp1 hs hk hR hhdr hcb⟩,
    ⟨c2, p2, hV (by unfold ChWord; omega) (by unfold ChWord; omega) (by unfold ChWord; omega) hv2,
      PointAt.stack hp2 hs hk hR hhdr hcb, hp2a⟩, fun t => ?_⟩
  obtain ⟨⟨cap, p, hv, h4, hsz, hes, hl⟩, hq⟩ := ht t
  have hw' : ∀ j < 11, ChWord (1808 + 104 * t.val + 8 * j) := fun j hj =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨t.val, t.isLt, j, hj, rfl⟩))))))
  refine ⟨⟨cap, p, hV (by simpa using hw' 0 (by decide)) (hw' 1 (by decide)) (hw' 2 (by decide)) hv, h4, hsz,
    EsAt.keep hes hs fun i hi hr => ?_, hVL hl⟩, fun q hq' => ?_⟩
  · rw [Array.length_toList, hsz] at hi
    exact rtMemT_not_stack hpre (kidBlk_heap hl (by omega) (by omega)) (hR _ hr)
  · obtain ⟨cap, p, h0, h8, hvl⟩ := hq q hq'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    have hq3 : q.1 = 24 ∨ q.1 = 48 ∨ q.1 = 72 := by rcases hq' with rfl | rfl | rfl <;> simp
    refine ⟨cap, p, hU ?_ h0, hU ?_ h8, hVL hvl⟩
    · rcases hq3 with h | h | h <;> rw [h]
      · exact hw' 3 (by decide)
      · exact hw' 6 (by decide)
      · exact hw' 9 (by decide)
    · rcases hq3 with h | h | h <;> rw [h]
      · exact hw' 4 (by decide)
      · exact hw' 7 (by decide)
      · exact hw' 10 (by decide)

/-- **Tree `t`'s children's length** loads as `4` from the local area (region 8). -/
theorem ChX.len_load {n : Nat} {s : GkrState} {r : List E × GkrFold} {σ : RtState} {g : Nat → BitVec 64}
    {d : MachineData} (h : ChX S σ0 m0 T sc a n s r σ g d) {env : Env}
    (h8 : env.regions[8]? = some (g 24, 3072)) (hm : env.mem0 = d.dmem) (t : Fin 3) :
    env.load 8 (1824 + 104 * t.val) 8 = 4#64 := by
  obtain ⟨cap, p, hv, -⟩ := (h.2.2.2.2 t).1
  have hu := hv.2.2
  rw [← hm] at hu
  rw [load_usize h8 (by
    rw [show 1824 + 104 * t.val = 1808 + 104 * t.val + 16 by omega]
    exact hu)]

omit [Host] in
/-- **The children's length `4`**: `len ≤ 3` (`jbe`) is false. -/
theorem kidLen_le3 [Kraken.Labels] {env : Env} {o : Nat} (h : env.load 8 o 8 = 4#64) :
    ((SBool.cmp .ult .W64 (.load 8 o 8) (.lit 3)).or (SBool.cmp .eq .W64 (.load 8 o 8) (.lit 3))).eval env =
      false := by
  simp only [SBool.eval, Sym.eval, h]
  decide

omit [Host] in
/-- **The children's length `4`**: `len < 4` (`jb`) is false. -/
theorem kidLen_lt4 [Kraken.Labels] {env : Env} {o : Nat} (h : env.load 8 o 8 = 4#64) :
    (SBool.cmp .ult .W64 (.load 8 o 8) (.lit 4)).eval env = false := by
  simp only [SBool.eval, Sym.eval, h]
  decide

/-- **The shape of `CH.kid t`**: the `ProverState` own region 0, the children own region 1
(ghost `195 + t`, 96 bytes, read-only, born), the `ProverState`'s alias. -/
structure KidShape (t : Fin 3) (B : Cut2) : Prop where
  std : Std B
  ps : B.rs[own 0]? = some (3, 288)
  kids : B.rs[own 1]? = some (195 + t.val, 96)
  length : B.rs.length = 27
  born : ∀ r ∈ B.born, r = 8 ∨ r = 9 ∨ 24 ≤ r
  bornK : own 1 ∈ B.born
  roK : own 1 ∈ B.ro
  ps_ro : own 0 ∉ B.ro
  aliases : B.aliases.tail = psA
  bounds : B.bounds.drop 17 = []
  dirty : B.dirty.tail = [(24, 0, 1)]
  task : ∀ g, (B.regions g)[24]? = some (g taskG, 1)

omit [Host] in
theorem kidShape [Kraken.Labels] (t : Fin 3) : KidShape t (CH.kid t.val) := by
  fin_cases t <;>
    exact ⟨cut2_std, rfl, rfl, rfl, by decide, by decide, by decide, by decide, rfl,
      List.drop_eq_nil_of_le (by simp [CH.kid, CH.cutC, BIN.cutB, cut3, cut2, alignB, constAl, consts_length]), rfl,
      cut3_task⟩

/-- **A leaf at `CH.kid t`** from a standard cut `A` (no own region past the `ProverState`) with `PCh`
at `4 t` children sent, the leaf writing nothing: RAX the children's pointer (ghost `195 + t`, the
word at `1816 + 104 t`), the children a new region in their block (`ChX`'s `VecLive`, at least four
`E`s); `PCh` kept, the children in memory. -/
theorem to_kid (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S) {A : Cut2} (hAs : Std A)
    (hAl : A.rs.length = 26) (hA0 : A.rs[own 0]? = some (3, 288)) (hAd : A.dirty.tail = [(24, 0, 1)])
    (hAt : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 24 ≤ r)
    (t : Fin 3) {n : Nat} {s : GkrState} {r : List E × GkrFold} {sp : Sponge} {bytes : List UInt8}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PCh rt S σ0 m0 T pool wp cell sc a n s r sp bytes (4 * t.val) (fun _ _ => True) g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (CH.kid t.val).i)) {τ : List (Nat × Sym)}
    (hok : edgeOk2 τ A (CH.kid t.val) 26 Sy CH.lims = true)
    (hτ : τ = [(195 + t.val, .load 8 (1816 + 104 * t.val) 8)]) (hw : writesWithin Sy [] = true) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (CH.kid t.val)
      (fun g d => Base m0 g d ∧ PCh rt S σ0 m0 T pool wp cell sc a n s r sp bytes (4 * t.val)
        (fun g d => EsAt d.dmem (g (195 + t.val)) (foldT r.2 t).toList) g d)
      (gOf τ (A.envAt k g st.data)) st' := by
  have hB := kidShape t
  have hb := hA.p.1
  have hfx := hA.fixed
  obtain ⟨hpr, -⟩ := hA.p.2
  have hg : ∀ j, j ≠ 195 + t.val → gOf τ (A.envAt k g st.data) j = g j := fun j hj =>
    BL.gOf_out (by rw [hτ]; simp only [List.mem_singleton]; rintro q rfl; exact fun h => hj h.symm) _
  have hgg : ∀ j, BaseG j → gOf τ (A.envAt k g st.data) j = g j := fun j hj =>
    hg j (by rcases hj with h | h <;> omega)
  have hkeys : KeepsBase τ = true := by subst hτ; fin_cases t <;> decide
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hps := ps_mem (m0 := m0) (a := a)
  have hso := hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim (A.envAt k g st.data) [] x → scratchRet m0 S x := fun x ⟨q, hq, _⟩ =>
    absurd hq List.not_mem_nil
  have hb' : Base m0 (gOf τ (A.envAt k g st.data)) st'.data := Base.next hgg hb (hm.df.trans hb.df)
  have hgPR : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129) ∨ (420 ≤ j ∧ j < 427)) →
      gOf τ (A.envAt k g st.data) j = g j := fun j hj => hg j (by
    rcases hj with rfl | rfl | ⟨u, rfl⟩ | hj | ⟨hj1, hj2⟩
    · omega
    · show 41 ≠ 195 + t.val; omega
    · fin_cases u <;> fin_cases t <;> decide
    · omega
    · omega)
  have hpr' := PR.stack hpre hpr hb' hgPR hso hk hR (X := fun σ g d => ChX S σ0 m0 T sc a n s r σ g d ∧ Q.LiveOff m0 S σ)
    fun σ _ hcb hx => ⟨ChX.frame hpre hx.1 hso hk hR (fun _ _ _ _ ⟨q, hq, _⟩ => absurd hq List.not_mem_nil)
      (hgg 24 (.inl (by omega)))
      (hg 201 (by omega)) hcb, hx.2⟩
  /- the children: their `Vec` at `1808 + 104 t`, at least four in a live block -/
  obtain ⟨σ, -, -, -, -, -, -, hx⟩ := hpr.rt
  obtain ⟨⟨cap, p, hv, h4, hsz, hes, hl⟩, -⟩ := hx.1.2.2.2.2 t
  have hlen : (foldT r.2 t).toList.length = 4 := by rw [Array.length_toList, hsz]
  have h8 : (A.envAt k g st.data).regions[8]? = some (g 24, 3072) := by
    rw [show (A.envAt k g st.data).regions = A.regions g from rfl, hAs.region g (by decide)]; rfl
  have hp' : gOf τ (A.envAt k g st.data) (195 + t.val) = p := by
    show (sv τ (195 + t.val)).eval (A.envAt k g st.data) = p
    rw [hτ]
    simp only [sv, List.lookup, beq_self_eq_true, Option.getD_some, Sym.eval]
    rw [load_usize h8 (by
      rw [show 1816 + 104 * t.val = 1808 + 104 * t.val + 8 by omega]
      exact hv.2.1), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hy : ∀ i < 96, RtMem σ0 T sc.lines m0.dmem (p + BitVec.ofNat 64 i) ∨
      InRegions (freedB a) (p + BitVec.ofNat 64 i) := fun i hi => kidBlk_heap hl (by omega) (by omega)
  have hnw : NoWrap p 96 := by have := hes.1; rwa [hlen] at this
  have hown :
      Mapped st'.data.dmem p 96 ∧ NoWrap p 96 ∧
      (∀ r2 b2 n2, r2 ≠ own 1 → ((CH.kid t.val).regions (gOf τ (A.envAt k g st.data)))[r2]? = some (b2, n2) →
        (own 1 ∉ (CH.kid t.val).ro ∨ r2 ∉ (CH.kid t.val).ro) → Apart p 96 b2 n2) ∧
      (own 1 ∉ (CH.kid t.val).born → ∀ i < 96, ¬Out σ0 S m0 T sc a (p + BitVec.ofNat 64 i)) ∧
      (own 1 ∈ (CH.kid t.val).born → ∀ i < 96, Out σ0 S m0 T sc a (p + BitVec.ofNat 64 i) ∨
        m0.dmem.get? (p + BitVec.ofNat 64 i) = none) := by
    refine fresh_born hpre hS hAs hB.std hAb hA hgg hb' (hB.task _) (by rw [hg taskG (by show 41 ≠ 195 + t.val; omega)]; exact hpr.task)
      hB.bornK (by decide) (fun i hi => hk _ (by rw [hes.2 i (by rw [esBytes_length, hlen]; omega)]; rfl)) hnw
      (fun i hi => by
        rcases hy i hi with (h | h | h) | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (line_blocks h)))
        · exact .inr (.inr (.inl h)))
      fun r2 b2 n2 hne h24 hro2 hrb2 => ?_
    have hl2 := regions_lt (B := CH.kid t.val) hrb2
    rw [hB.length] at hl2
    rcases (show r2 = own 0 ∨ r2 = own 1 by unfold own; omega) with rfl | rfl
    · rw [regions_some hB.ps] at hrb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb2)
      rw [hg 3 (by omega), h3]
      refine LayoutTables.apart_of_sep (Q := fun y => RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y)
        (by decide) (by decide) hy fun i hi hq => ?_
      rcases hq with hq | hq
      · exact regions_not_rtMem hpre ⟨_, hps, inRange_add_self hi⟩ hq
      · exact (ps_apart hpre).2 i hi hq
    · exact absurd rfl hne
  refine pstep hpre hS hAs hB.std hA hm hpc hok hkeys (fun q hq => ?_) ?_ (ps_alias hB.ps hB.aliases)
    (fun q hq => by rw [hB.bounds] at hq; cases hq) ⟨hpr', ?_⟩
  · -- the writes: the stack, `IN_TASK`'s byte, the `ProverState`
    simp only [hAd, CH.lims, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (hAt g) (hB.task _)
        (List.mem_of_mem_tail (by rw [hB.dirty]; exact List.mem_singleton_self _)) (hg taskG (by show 41 ≠ 195 + t.val; omega)) h)
    · exact .inl rfl
    · exact .inl rfl
    · have hreg0 : (A.envAt k g st.data).regions[own 0]? = some (g 3, 288) := regions_some hA0
      have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
      refine .inr fun x ⟨q, hq, b, sz, hrb, h1, h2⟩ => .inr (.inr ?_)
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h3] at h1 h2
      exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := A) hrb) (by rw [hAl]; decide)
  · -- the new region: the children, in their block, born
    intro r' hr b n' hrb
    have hl2 := regions_lt (B := CH.kid t.val) hrb
    rw [hB.length] at hl2
    obtain rfl : r' = own 1 := by unfold own; omega
    rw [regions_some hB.kids, hp'] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    exact hown
  · -- the children
    show EsAt st'.data.dmem (gOf τ (A.envAt k g st.data) (195 + t.val)) (foldT r.2 t).toList
    rw [hp']
    exact EsAt.keep hes hso fun _ _ ⟨q, hq, _⟩ => absurd hq List.not_mem_nil

/-- **From `ch` to tree 0's children** (`CH.kid 0`): the children's length `4` (`ChX`), so the
panic's branch (8823) is never taken. -/
theorem ch_kid0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {n : Nat} {s : GkrState} {r : List E × GkrFold} {sp : Sponge} {bytes : List UInt8}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) ch
      (fun g d => Base m0 g d ∧ PCh rt S σ0 m0 T pool wp cell sc a n s r sp bytes 0 (fun _ _ => True) g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0)
      (CH.kid 0) (fun g d => Base m0 g d ∧ PCh rt S σ0 m0 T pool wp cell sc a n s r sp bytes 0
        (fun g d => EsAt d.dmem (g 195) (foldT r.2 0).toList) g d) g' st') st := by
  have hAs : Std ch := cut2_std
  have h8 : (ch.envAt k g st.data).regions[8]? = some (g 24, 3072) := by
    rw [show (ch.envAt k g st.data).regions = ch.regions g from rfl, hAs.region g (by decide)]; rfl
  obtain ⟨σ, -, -, -, -, -, -, hx⟩ := hA.p.2.1.rt
  have hl : (ch.envAt k g st.data).load 8 1824 8 = 4#64 := ChX.len_load hx.1 h8 rfl 0
  refine hA.walk hp CH.wkCh ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h1 := hc.1
    simp only [kidLen_le3 hl] at h1
    cases h1
  · have hok := CH.okChKid0
    rw [CH.srcKids.1] at hok
    exact .done _ ⟨_, to_kid (t := 0) hpre hS hAs rfl rfl rfl cut3_task (by decide) hA hm hpc hok rfl
      CH.stillKids.1⟩

/-- **From the last `add_scalar` of tree `t` to tree `t + 1`'s children** (`asRet 2714 → kid 1`,
`asRet 2738 → kid 2`): the children's length `4`, the panic's branch (8823) never taken. -/
theorem as_kid (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    (t : Fin 3) (ht : t.val ≠ 0) {n : Nat} {s : GkrState} {r : List E × GkrFold} {sp : Sponge} {bytes : List UInt8}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (CH.asRet (2690 + 24 * t.val))
      (fun g d => Base m0 g d ∧ PCh rt S σ0 m0 T pool wp cell sc a n s r sp bytes (4 * t.val) (fun _ _ => True) g d)
      g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0)
      (CH.kid t.val) (fun g d => Base m0 g d ∧ PCh rt S σ0 m0 T pool wp cell sc a n s r sp bytes (4 * t.val)
        (fun g d => EsAt d.dmem (g (195 + t.val)) (foldT r.2 t).toList) g d) g' st') st := by
  have hAs : Std (CH.asRet (2690 + 24 * t.val)) := cut2_std
  have h8 : ((CH.asRet (2690 + 24 * t.val)).envAt k g st.data).regions[8]? = some (g 24, 3072) := by
    rw [show ((CH.asRet (2690 + 24 * t.val)).envAt k g st.data).regions = (CH.asRet (2690 + 24 * t.val)).regions g
      from rfl, hAs.region g (by decide)]; rfl
  obtain ⟨σ, -, -, -, -, -, -, hx⟩ := hA.p.2.1.rt
  have hl := ChX.len_load hx.1 h8 rfl t
  fin_cases t
  · exact absurd rfl ht
  · have hl : ((CH.asRet 2714).envAt k g st.data).load 8 1928 8 = 4#64 := hl
    refine hA.walk hp CH.wkAS2714 ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
    · have h1 := hc.1
      simp only [kidLen_lt4 hl] at h1
      cases h1
    · have hok := CH.okAs2714Kid1
      rw [CH.srcKids.2.1] at hok
      exact .done _ ⟨_, to_kid (t := 1) hpre hS hAs rfl rfl rfl cut3_task (by decide) hA hm hpc hok rfl
        CH.stillKids.2.1⟩
  · have hl : ((CH.asRet 2738).envAt k g st.data).load 8 2032 8 = 4#64 := hl
    refine hA.walk hp CH.wkAS2738 ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
    · have h1 := hc.1
      simp only [kidLen_lt4 hl] at h1
      cases h1
    · have hok := CH.okAs2738Kid2
      rw [CH.srcKids.2.2] at hok
      exact .done _ ⟨_, to_kid (t := 2) hpre hS hAs rfl rfl rfl cut3_task (by decide) hA hm hpc hok rfl
        CH.stillKids.2.2⟩

end

end

end ProverAsm.Bus.X64.Products.R
