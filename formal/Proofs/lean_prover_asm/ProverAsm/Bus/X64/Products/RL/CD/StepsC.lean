module

public import ProverAsm.Bus.X64.Products.RL.CD.WalksC

/-!
# `gkr::prove_products_with`: `RL`'s part c, its steps

From part c's entry `c0` to the counts halved (`h721`), and from `h721` and the allocations (`pm0`,
`pm1`, `pm2`) to the next `free`, tree or part d: `cd_to` over `WalksC`'s walks, `PR` carried
with the `SplitEq`'s tables live (`XC`).
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

/-- Tree `t`'s blocks: its values' and runs', and its groups' old block when `grp`. -/
def trB (g : Nat → BitVec 64) (t : Nat) (grp : Bool) : List (BitVec 64 × Nat) :=
  vblk 24 (stG g t 0) (stG g t 1) ++ vblk 16 (stG g t 3) (stG g t 4) ++
    if grp then vblk 1536 (stG g t 7) (stG g t 8) else []

/-- The `SplitEq`'s tables' blocks. -/
def seB (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  vblk 24 (g 1012) (g 1002) ++ vblk 24 (g 1009) (g 1010) ++ vblk 192 (g 1000 >>> 3) (g 1004)

/-- The blocks part c holds by the trees' states and the `SplitEq` once the trees before `n` are
handled: their groups' old blocks no more (freed, or held among the new ones). -/
def ownC (n : Nat) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  trB g 0 (decide (n ≤ 0)) ++ trB g 1 (decide (n ≤ 1)) ++ trB g 2 (decide (n ≤ 2)) ++ seB g

theorem ownC_zero (g : Nat → BitVec 64) : ownC 0 g = liveBlocks g := by
  simp [ownC, trB, seB, liveBlocks, List.finRange_succ]

/-- Handling tree `t` takes its groups' old block out of `ownC`. -/
theorem ownC_succ (g : Nat → BitVec 64) {t : Nat} (ht : t < 3) :
    (ownC t g).Perm (vblk 1536 (stG g t 7) (stG g t 8) ++ ownC (t + 1) g) := by
  rw [List.perm_iff_count]
  intro b
  interval_cases t <;> simp [ownC, trB, List.count_append] <;> omega

/-- **Part c's own facts once the trees before `n` are handled**: it holds (`Owns`) `ownC n`'s
blocks and some others `nb` (the trees' groups' blocks from then on). -/
def XC (T : Nat) (sc : Scratches) (n : Nat) (bk : BitVec 64 × Nat → Prop) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ nb, Owns bk T sc (ownC n g ++ nb) σ d.dmem

/-- **Part c's facts at its cut `i`** (by directive): `XC` of the trees handled there (`cdIdx`),
and at a `free` of a tree's groups' old block (`cfCut`) its capacity not `0`. -/
def xcAt (T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (i : Nat) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  XC T sc (cdIdx i) bk σ g d ∧ (cfCut i = true → stG g (cdIdx i) 7 ≠ 0)

/-- `ownC` reads only ghosts `rlKeep` keeps. -/
theorem ownC_carry {n : Nat} {g g' : Nat → BitVec 64} (hg : ∀ j, rlKeep j = true → g' j = g j) :
    ownC n g' = ownC n g := by
  have e : ∀ j, rlKeep j = true → g' j = g j := hg
  simp only [ownC, trB, seB, stG, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd]
  rw [e 1700 (by decide), e 1701 (by decide), e 1703 (by decide), e 1704 (by decide), e 1707 (by decide),
    e 1708 (by decide), e 1710 (by decide), e 1711 (by decide), e 1713 (by decide), e 1714 (by decide),
    e 1717 (by decide), e 1718 (by decide), e 1720 (by decide), e 1721 (by decide), e 1723 (by decide),
    e 1724 (by decide), e 1727 (by decide), e 1728 (by decide), e 1012 (by decide), e 1002 (by decide),
    e 1009 (by decide), e 1010 (by decide), e 1000 (by decide), e 1004 (by decide)]

/-- `XC n` gives `XC m` for `n ≤ m`: the groups' old blocks of the trees between join `nb`. -/
theorem XC.le {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} {n m : Nat} (h : XC T sc n bk σ g d) (hnm : n ≤ m) :
    XC T sc m bk σ g d := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨nb, ho⟩ := ih
    by_cases hm : m < 3
    · have hp : (ownC m g ++ nb).Perm (ownC (m + 1) g ++ (vblk 1536 (stG g m 7) (stG g m 8) ++ nb)) := by
        refine ((ownC_succ g hm).append_right nb).trans ?_
        rw [List.perm_iff_count]
        intro b
        simp only [List.count_append]
        omega
      exact ⟨_, ho.mono (fun b hb => hp.mem_iff.mpr hb) (hp.nodup_iff.mp ho.nodup)⟩
    · have e : ownC (m + 1) g = ownC m g := by
        simp [ownC, show ¬m + 1 ≤ 0 by omega, show ¬m ≤ 0 by omega, show ¬m + 1 ≤ 1 by omega,
          show ¬m ≤ 1 by omega, show ¬m + 1 ≤ 2 by omega, show ¬m ≤ 2 by omega]
      exact ⟨nb, e ▸ ho⟩

/-- `XC` across a change of ghosts that keeps `rlKeep`'s and of memory that keeps the scratches'
cells, the runtime keeping the live blocks live. -/
theorem XC.carry {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ σ' : RtState}
    {g g' : Nat → BitVec 64} {d d' : MachineData} {n : Nat} (h : XC T sc n bk σ g d)
    (hg : ∀ j, rlKeep j = true → g' j = g j) (hc : CellsKept T sc d.dmem d'.dmem) (hkl : KeepsLive σ σ') :
    XC T sc n bk σ' g' d' := by
  obtain ⟨nb, ho⟩ := h
  exact ⟨nb, by rw [ownC_carry hg]; exact ho.keep hc hkl⟩

/-- **`XC` across the `free` of tree `t`'s groups' old block** (capacity not `0`): `XC (t + 1)`. -/
theorem XC.free {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ σ' : RtState}
    {g : Nat → BitVec 64} {d d' : MachineData} {t : Nat} (ht : t < 3) (h : XC T sc t bk σ g d)
    (h0 : stG g t 7 ≠ 0) (hc : CellsKept T sc d.dmem d'.dmem)
    (hl : σ'.live = σ.live.erase (stG g t 8, 1536 * (stG g t 7).toNat)) :
    XC T sc (t + 1) bk σ' g d' := by
  obtain ⟨nb, ho⟩ := h
  have hp : (ownC t g ++ nb).Perm ((stG g t 8, 1536 * (stG g t 7).toNat) :: (ownC (t + 1) g ++ nb)) := by
    have := (ownC_succ g ht).append_right nb
    rwa [vblk, ite_eq_right_of_eq_false _ _ (eq_false h0)] at this
  have ho' := (ho.mono (fun b hb => hp.mem_iff.mpr hb) (hp.nodup_iff.mp ho.nodup)).free
    (List.mem_cons_self ..) hc hl
  rw [List.erase_cons_head] at ho'
  exact ⟨nb, ho'⟩

/-- Tree `t`'s groups' old block, its capacity not `0`, is one `XC t` holds. -/
theorem XC.mem {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} {t : Nat} (ht : t < 3) (h : XC T sc t bk σ g d)
    (h0 : stG g t 7 ≠ 0) :
    (stG g t 8, 1536 * (stG g t 7).toNat) ∈ σ.live ∧ bk (stG g t 8, 1536 * (stG g t 7).toNat) ∧
      NoLine T sc [(stG g t 8, 1536 * (stG g t 7).toNat)] d.dmem := by
  obtain ⟨nb, ho⟩ := h
  have hm : (stG g t 8, 1536 * (stG g t 7).toNat) ∈ ownC t g ++ nb :=
    List.mem_append_left _ ((ownC_succ g ht).mem_iff.mpr (by rw [vblk, ite_eq_right_of_eq_false _ _ (eq_false h0)]; simp))
  exact ⟨(ho.live _ hm).1, (ho.live _ hm).2, ho.noLine.keep (fun _ _ _ _ => rfl) fun b hb => by
    rw [List.mem_singleton.mp hb]; exact hm⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
/-- **`XC` across an allocation** of the nonempty block `q`, allowed by `bk`, new among the live
blocks (`Owns.alloc`): it joins the new blocks. -/
theorem XC.alloc {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ σ' : RtState}
    {g : Nat → BitVec 64} {d d' : MachineData} {n : Nat} (h : XC T sc n bk σ g d) {q : BitVec 64 × Nat}
    (hq : 0 < q.2) (hbq : bk q) (hc : CellsKept T sc d.dmem d'.dmem) (hl : σ'.live = q :: σ.live)
    (hla : LiveDisjoint σ') : XC T sc n bk σ' g d' := by
  obtain ⟨nb, ho⟩ := h
  have ho' := ho.alloc hq hbq hc hl hla fun b hb _ => hb
  have hp : (q :: (ownC n g ++ nb)).Perm (ownC n g ++ q :: nb) := List.perm_middle.symm
  exact ⟨q :: nb, ho'.mono (fun b hb => hp.mem_iff.mpr hb) (hp.nodup_iff.mp ho'.nodup)⟩

/-- Part c's facts carried along a walk checked by `xcOk`: to trees handled no fewer, the capacity
at a `free` not `0` by the leaf's branch (`nzC`). -/
theorem xc_next {bk : BitVec 64 × Nat → Prop} {A : Cut2} {Bs : List Cut2} {lv : List Leaf}
    (hok : xcOk A Bs (some lv) = true) {g : Nat → BitVec 64} {d : MachineData} {lf : Leaf} (hlf : lf ∈ lv)
    {B : Cut2} (hB : B ∈ Bs) (hst : lf.stop = .at B.i) (hc : CondsOk (A.envAt k g d) lf.conds)
    {σ : RtState} {g' : Nat → BitVec 64} {d' : MachineData} (hg : ∀ j, rlKeep j = true → g' j = g j)
    (hcl : CellsKept T sc d.dmem d'.dmem) (hx : xcAt T sc bk A.i σ g d) : xcAt T sc bk B.i σ g' d' := by
  have h := List.all_eq_true.mp hok lf hlf
  simp only [hst, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
    decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with h | ⟨hle, hcf⟩
  · exact absurd (by simp) (h B hB)
  refine ⟨(hx.1.le hle).carry hg hcl fun _ h => h, fun hB => ?_⟩
  have ht := cfCut_lt hB
  have hm := mem_of_allOf hc (hcf.resolve_left (by simp [hB]))
  rw [stG, hg _ (by simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)]
  exact nzC_ne hm

/-- **A walk of part c** with no call (`walkR`, `xcOk`): from a `Plain` cut with `PR` and its facts
(`xcAt`), at one of the `Plain` cuts `Bs` with theirs, or at a stop. -/
theorem xc_to (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} {Bs : List Cut2} (hAp : Plain A) (hBs : ∀ B ∈ Bs, Plain B)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD A.i A.S = some lv)
    (hok : walkR A Bs [] cdCallee [] cdPanics (some lv) = true) (hxc : xcOk A Bs (some lv) = true) :
    Eventually (step1 Host.exe) (fun s => (∃ B ∈ Bs, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 B
      (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i) s) ∨ AtStop s) st :=
  rl_walkR hp hpre hS hAp hBs hA hw hok cdPanics_sites
    (X' := fun B => xcAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
    (fun _ hlf _ hB hst hc _ _ _ hg _ hcl hx => xc_next hxc hlf hB hst hc hg hcl hx) (fun _ _ h => .inr h)
    (fun B hB _ g' h => .done _ (.inl ⟨B, hB, g', h⟩)) (fun _ _ _ _ hC => absurd hC List.not_mem_nil)
    (fun _ _ _ hn => absurd hn List.not_mem_nil)

/-- **The `free` of tree `t`'s groups' old block** (`cf<t>` to `fr<t>`, `rl_free`): its capacity not
`0` there, the block `XC t` holds is live, a `Blk` and no scratch's line; after it `XC (t + 1)`. -/
theorem cf_fr (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {A C : Cut2}
    (hAp : Plain A) (hCp : Plain C) (ht : cdIdx C.i = cdIdx A.i + 1) (hcf : cfCut A.i = true)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD A.i A.S = some lv)
    (hok : walkR A [] [C] cdCallee [] cdPanics (some lv) = true)
    (hcr : callR A C cdCallee [(.rdi, .var (1700 + 10 * cdIdx A.i + 8))] (some lv) = true)
    (hfr : lbOk C "free" (some lv) = true) (hres : cdCallee C = {}) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9)
    (hcfC : cfCut C.i = false) :
    Eventually (step1 Host.exe) (fun s => CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 C
      (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) C.i) s ∨ AtStop s) st := by
  have hlt := cfCut_lt hcf
  refine rl_walkR hp hpre hS hAp (fun _ h => absurd h List.not_mem_nil) hA hw hok cdPanics_sites
    (X' := fun _ => fun _ _ _ => True) (fun _ _ _ h => absurd h List.not_mem_nil) (fun _ _ h => .inr h)
    (fun _ h => absurd h List.not_mem_nil) ?_ (fun _ _ _ hn => absurd hn List.not_mem_nil)
  rintro lf hlf lb C' hC' hs he st1 ⟨hm, -, hpc⟩
  simp only [List.mem_singleton] at hC'
  subst C'
  rw [hs] at hpc
  have hlb : lb = "free" := lbOk_leaf hfr hlf hs
  obtain ⟨hkeys, hres', hp26, hkp, hexf, hlim, hrsp, hregs⟩ := callR_leaf hcr hlf hs
  rw [hres] at hkeys hres' hp26 hkp hexf hlim he
  have hex : ∀ j, rlKeep j = true → (exOf ({} : Callee).res ({} : Callee).resM).contains j = false :=
    fun j _ => rfl
  have hrdi : reg st1.data .rdi = stG g (cdIdx A.i) 8 :=
    hm.regs .rdi _ (hregs (.rdi, .var (1700 + 10 * cdIdx A.i + 8)) (by simp))
  refine Eventually.mono (rl_free hpre hS hSr hfree hAp hAb hCp hA hm hrsp hlb hpc he hp26 hkeys hres'
    (fun j hj => rlKeep_lookup hkp (rlKeep_PRG hj)) (fun j hj => hex j (rlKeep_PRG hj))
    (by simpa using hlim) (n := 1536 * (stG g (cdIdx A.i) 7).toNat) (X' := xcAt T sc (Blk σ0 m0 T pool wp cell sc a) C.i)
    (fun σ _ hx _ => by rw [hrdi]; exact hx.1.mem hlt (hx.2 hcf)) fun σ σ' st2 _ hx hl hcl => ?_)
    fun s h => .inl ⟨_, h⟩
  have hg : ∀ j, rlKeep j = true →
      gC (σOf (exOf ({} : Callee).res ({} : Callee).resM) A C lf.S) ({} : Callee).res ({} : Callee).resM
        (A.envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (rlKeep_lookup hkp hj) (hex j hj)
  refine ⟨?_, fun hc' => by rw [hcfC] at hc'; cases hc'⟩
  · rw [ht]
    rcases hl with hl | hl
    · exact (hx.1.le (Nat.le_succ _)).carry hg hcl fun b hb => by rw [hl]; exact hb
    · rw [hrdi] at hl
      exact (hx.1.free hlt (hx.2 hcf) hcl hl).carry hg (fun _ _ _ _ => rfl) fun _ h => h

/-- At one of the cuts `Bs` of part c with its facts, or at a stop. -/
abbrev XNextC (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (Bs : List Cut2) (s : MachineState) : Prop :=
  (∃ B ∈ Bs, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 B (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i) s) ∨
    AtStop s

/-- **From after tree `t`'s `free` (`fr<t>`)**: the next trees' cuts (`xc_next`) or its new groups'
block, `posix_memalign(672(%rsp), 64, n)` returning to `pm<t>` (`rl_posixMemalign`; the block, when
nonempty, joins `XC`'s, `XC.alloc`). -/
theorem fr_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) {A C : Cut2}
    {Bs : List Cut2} (hAp : Plain A) (hBs : ∀ B ∈ Bs, Plain B) (hCp : Plain C) (ht : cdIdx C.i = cdIdx A.i)
    (hcfC : cfCut C.i = false) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD A.i A.S = some lv)
    (hok : walkR A Bs [C] cdCallee [] cdPanics (some lv) = true) (hxc : xcOk A Bs (some lv) = true)
    (hcr : callR A C cdCallee [(.rdi, .ptr 8 672), (.rsi, .lit 64)] (some lv) = true)
    (hlb : lbOk C "posix_memalign" (some lv) = true)
    (hcl : (cdCallee C).clim = [(8, 672, 680)]) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 (C :: Bs)) st := by
  refine rl_walkR hp hpre hS hAp hBs hA hw hok cdPanics_sites
    (X' := fun B => xcAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
    (fun _ hlf _ hB hst hc _ _ _ hg _ hcl hx => xc_next hxc hlf hB hst hc hg hcl hx) (fun _ _ h => .inr h)
    (fun B hB _ g' h => .done _ (.inl ⟨B, List.mem_cons_of_mem _ hB, g', h⟩)) ?_
    (fun _ _ _ hn => absurd hn List.not_mem_nil)
  rintro lf hlf lb C' hC' hs he st1 ⟨hm, -, hpc⟩
  simp only [List.mem_singleton] at hC'
  subst C'
  rw [hs] at hpc
  have hlb' : lb = "posix_memalign" := lbOk_leaf hlb hlf hs
  obtain ⟨hkeys, hres, hp26, hkp, hexf, hlim, hrsp, hregs⟩ := callR_leaf hcr hlf hs
  rw [hcl] at hlim
  have he' : callOk2 (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res (cdCallee C).resM
      A C (pOf (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (exOf (cdCallee C).res (cdCallee C).resM) A C)
      lf.S (limOf lf.S) [(8, 672, 680)] [] = true := by
    rw [← hcl]; exact he
  have hex : ∀ j, rlKeep j = true → (exOf (cdCallee C).res (cdCallee C).resM).contains j = false :=
    fun j hj => Bool.eq_false_iff.mpr fun h => by
      have := List.any_eq_true.mpr ⟨j, List.contains_iff_mem.mp h, hj⟩
      rw [hexf] at this; cases this
  have hrsi : ∃ j, 3 ≤ j ∧ (reg st1.data .rsi).toNat = 2 ^ j :=
    ⟨6, by decide, by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (hregs (.rsi, .lit 64) (by simp))]; rfl⟩
  refine Eventually.mono (rl_posixMemalign hpre hS hSr hpm hAp hAb hCp hA hm hrsp hlb' hpc (o := 672) (by decide)
    he' hp26 hkeys hres (fun j hj => rlKeep_lookup hkp (rlKeep_PRG hj)) (fun j hj => hex j (rlKeep_PRG hj))
    hlim (hregs (.rdi, .ptr 8 672) (by simp)) hrsi
    (X' := xcAt T sc (Blk σ0 m0 T pool wp cell sc a) C.i) fun σ σ' st2 _ hx hc hout => ?_)
    fun s h => .inl ⟨C, List.mem_cons_self .., _, h⟩
  have hg : ∀ j, rlKeep j = true → gC (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res
      (cdCallee C).resM (A.envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (rlKeep_lookup hkp hj) (hex j hj)
  refine ⟨?_, fun h => by rw [hcfC] at h; cases h⟩
  rw [ht]
  rcases hout with ⟨q, -, -, hlv, hld, hblk⟩ | ⟨-, hlv⟩
  · by_cases hn : 0 < (reg st1.data .rdx).toNat
    · exact (hx.1.alloc hn (hblk hn) hc hlv hld).carry hg (fun _ _ _ _ => rfl) fun _ h => h
    · exact hx.1.carry hg hc fun b hb => by rw [hlv]; exact List.mem_cons_of_mem _ hb
  · exact hx.1.carry hg hc fun b hb => by rw [hlv]; exact hb

/-- The step's facts at a cut of part c. -/
abbrev XAt (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (A : Cut2) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
    (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
      (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st

/-- **`c0 → h721`**. -/
theorem c0_h721 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 c0 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [h721]) st :=
  xc_to hp hpre hS c0_plain (by simp [h721_plain]) hA wc0 (wc0 ▸ okc0) (wc0 ▸ xcc0)

/-- **From `h721`: the old blocks' `free`s or the next tree, or part d**. -/
theorem h721_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 h721 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [cf0, fr0, cf1, fr1, cf2, fr2, d0]) st :=
  xc_to hp hpre hS h721_plain
    (by simp [cf0_plain, fr0_plain, cf1_plain, fr1_plain, cf2_plain, fr2_plain, d0_plain]) hA wh721
    (wh721 ▸ okh721) (wh721 ▸ xch721)

/-- **From `pm0`: tree 1's old block's `free` or its allocation, tree 2's, or part d**. -/
theorem pm0_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 pm0 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [cf1, fr1, cf2, fr2, d0]) st :=
  xc_to hp hpre hS pm0_plain (by simp [cf1_plain, fr1_plain, cf2_plain, fr2_plain, d0_plain]) hA wpm0
    (wpm0 ▸ okpm0) (wpm0 ▸ xcpm0)

/-- **From `pm1`: tree 2's old block's `free` or its allocation, or part d**. -/
theorem pm1_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 pm1 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [cf2, fr2, d0]) st :=
  xc_to hp hpre hS pm1_plain (by simp [cf2_plain, fr2_plain, d0_plain]) hA wpm1 (wpm1 ▸ okpm1) (wpm1 ▸ xcpm1)

/-- **From `pm2`: part d**. -/
theorem pm2_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 pm2 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [d0]) st :=
  xc_to hp hpre hS pm2_plain (by simp [d0_plain]) hA wpm2 (wpm2 ▸ okpm2) (wpm2 ▸ xcpm2)

/-- **The `free` of tree 0's groups' old block** (`cf0 → fr0`). -/
theorem cf0_fr0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 cf0 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [fr0]) st :=
  Eventually.mono (cf_fr hp hpre hS hSr hfree cf0_plain fr0_plain rfl rfl hA wcf0 (wcf0 ▸ okcf0) (wcf0 ▸ crcf0)
    (wcf0 ▸ frcf0) rfl (by decide) rfl) fun _ h => h.imp_left fun h => ⟨_, List.mem_singleton_self _, h⟩

/-- **The `free` of tree 1's groups' old block** (`cf1 → fr1`). -/
theorem cf1_fr1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 cf1 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [fr1]) st :=
  Eventually.mono (cf_fr hp hpre hS hSr hfree cf1_plain fr1_plain rfl rfl hA wcf1 (wcf1 ▸ okcf1) (wcf1 ▸ crcf1)
    (wcf1 ▸ frcf1) rfl (by decide) rfl) fun _ h => h.imp_left fun h => ⟨_, List.mem_singleton_self _, h⟩

/-- **The `free` of tree 2's groups' old block** (`cf2 → fr2`). -/
theorem cf2_fr2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 cf2 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [fr2]) st :=
  Eventually.mono (cf_fr hp hpre hS hSr hfree cf2_plain fr2_plain rfl rfl hA wcf2 (wcf2 ▸ okcf2) (wcf2 ▸ crcf2)
    (wcf2 ▸ frcf2) rfl (by decide) rfl) fun _ h => h.imp_left fun h => ⟨_, List.mem_singleton_self _, h⟩

/-- **From `fr0`**: tree 0's new groups' block (`pm0`), the next trees', or part d. -/
theorem fr0_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 fr0 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 (pm0 :: [cf1, fr1, cf2, fr2, d0])) st :=
  fr_next hp hpre hS hSr hpm fr0_plain (by simp [cf1_plain, fr1_plain, cf2_plain, fr2_plain, d0_plain]) pm0_plain rfl rfl hA wfr0 (wfr0 ▸ okfr0)
    (wfr0 ▸ xcfr0) (wfr0 ▸ crfr0) (wfr0 ▸ lbfr0) rfl (by decide)

/-- **From `fr1`**: tree 1's new groups' block (`pm1`), the next trees', or part d. -/
theorem fr1_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 fr1 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 (pm1 :: [cf2, fr2, d0])) st :=
  fr_next hp hpre hS hSr hpm fr1_plain (by simp [cf2_plain, fr2_plain, d0_plain]) pm1_plain rfl rfl hA wfr1 (wfr1 ▸ okfr1)
    (wfr1 ▸ xcfr1) (wfr1 ▸ crfr1) (wfr1 ▸ lbfr1) rfl (by decide)

/-- **From `fr2`**: tree 2's new groups' block (`pm2`), the next trees', or part d. -/
theorem fr2_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 fr2 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 (pm2 :: [d0])) st :=
  fr_next hp hpre hS hSr hpm fr2_plain (by simp [d0_plain]) pm2_plain rfl rfl hA wfr2 (wfr2 ▸ okfr2)
    (wfr2 ▸ xcfr2) (wfr2 ▸ crfr2) (wfr2 ▸ lbfr2) rfl (by decide)

end

end

end ProverAsm.Bus.X64.Products.RL.CD
