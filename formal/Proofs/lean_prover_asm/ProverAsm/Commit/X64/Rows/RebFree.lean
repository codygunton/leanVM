module

public import ProverAsm.Commit.X64.Rows.RebFreeCuts
public meta import ProverAsm.Commit.X64.Rows.RebFreeCuts
public import ProverAsm.Commit.X64.Rows.CosetFacts
public import ProverAsm.Commit.X64.Rows.SinceLater
public import ProverAsm.Commit.X64.Rows.TailRun
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`, tag 2: the frees after `Rebuild::run` (729 to 756)

`FreePre` is what the walk needs: the machine `m` with the memory at 729, a runtime state `σv` that owns also the
blocks of the sub-blocks' rows, which the loop frees, and not the block of the records, which the loop reads.

- `frees_run`: from 729 to 752, with the blocks `cs.map Coset.blk` freed;
- `recs_run`: from 752 to 756, with the block of the records freed, from a state that owns that block too.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)

set_option Elab.async false

@[expose] public section

/-- The ghosts that name the regions of the GOT slots and of the stack argument. -/
structure GotG [Kraken.Labels] (m : MachineData) (g : Nat → BitVec 64) : Prop where
  g18 : g 18 = gotAddr "malloc"
  g19 : g 19 = gotAddr "memcpy"
  g20 : g 20 = off (rspOf m) 8
  g57 : g 57 = gotAddr "free"

/-- **What the frees need**: the code's view of the memory, the blocks `bl` that are freed, live and `σv`'s. -/
structure FreePre [Host] (rt : Runtime) (S : Nat) (σv σ : RtState) (m : MachineData) (ps : List Nat) (len : Nat)
    (bl : List (BitVec 64 × Nat)) : Prop where
  ctx : Ctx 608 S [] σv m
  al : (rspOf m).toNat % 16 = 8
  ground : ∀ r ∈ gl ps len m, NoWrap r.1 r.2 ∧ ∀ i < r.2, Mine [] σv S m (off r.1 i)
  resGot : GotApart (reg m .rdi) 24
  rt : RtOk rt σv m σ m
  live : ∀ b ∈ bl, b ∈ σ.live
  own : ∀ b ∈ bl, ∀ i < b.2, σv.own (b.1 + BitVec.ofNat 64 i)
  nodup : bl.Nodup

/-- What stays true: the flag, the ghosts `g1` below 62 but the record's, and the runtime, with its live blocks `l`. -/
structure FreeG [Kraken.Labels] (rt : Runtime) (σv : RtState) (m : MachineData) (g1 : Nat → BitVec 64)
    (l : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  same : ∀ j < 62, j ≠ 33 → g j = g1 j
  rt : ∃ σ, RtOk rt σv m σ d ∧ σ.live = l

end

public section

sym_walk wFA := run code jtF cutsF fA.i fA.S
sym_walk wFL := run code jtF cutsF fL.i fL.S
sym_walk wFR := run code jtF cutsF fR.i fR.S
sym_walk wFE := run code jtF cutsF fE.i fE.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σv σ : RtState} {m : MachineData} {ps : List Nat} {len : Nat}
  {bl : List (BitVec 64 × Nat)} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g1 : Nat → BitVec 64}
  {st : MachineState}

/-- **The cuts are standard**: eight regions, and perhaps the record that is read. -/
theorem free_std (h : FreePre rt S σv σ m ps len bl) {ex : List (Nat × Nat)} (hrs : c.rs = rs1 ++ (57, 8) :: ex)
    (hG : GotG m g) (hA : At2 k m 608 (Out 608 [] σv S m) (Hp σv m) c P g st (rtRel σv.own))
    (hx : ∀ (i : Nat) (b : BitVec 64) (z : Nat), (ex.map fun p => (g p.1, p.2))[i]? = some (b, z) → 0 < z ∧ NoWrap b z ∧
      ∀ j < z, Mine [] σv S m (b + BitVec.ofNat 64 j)) :
    StdCut 608 (8 + ex.length) [1] [] σv S m c g := by
  have hr : c.regions g = [(rspOf m - BitVec.ofNat 64 608, 616), (reg m .rdi, 24), (reg m .rsi, 48), (reg m .rdx, 72),
      (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (off (rspOf m) 8, 8), (gotAddr "free", 8)] ++
      ex.map fun p => (g p.1, p.2) := by
    have h5 : g 5 = reg m .rdi := hA.fixed.regs .rdi
    have h4 : g 4 = reg m .rsi := hA.fixed.regs .rsi
    have h3 : g 3 = reg m .rdx := hA.fixed.regs .rdx
    rw [← base17 hA, ← hG.g18, ← hG.g19, ← hG.g20, ← hG.g57, ← h5, ← h4, ← h3]
    show c.rs.map _ = _
    rw [hrs]; rfl
  refine ⟨by rw [hr]; rfl, fun i b z h0 h3 hb => ?_, fun i hi b z hb => ?_, fun i hi => ?_⟩
  · rw [hr] at hb
    have gm : ∀ x ∈ gl ps len m, 0 < x.2 → 0 < x.2 ∧ NoWrap x.1 x.2 ∧ ∀ j < x.2, Mine [] σv S m (x.1 + BitVec.ofNat 64 j) :=
      fun x hx h0 => ⟨h0, h.ground x hx⟩
    rcases Nat.lt_or_ge i 8 with h8 | h8
    · rw [List.getElem?_append_left (by simpa using h8)] at hb
      have mO : ∀ {x}, x ∈ objs ps len (reg m .rcx) m → x ∈ gl ps len m := fun h => List.mem_append_left _ h
      have mG : ∀ {x}, x ∈ [(off (rspOf m) 8, 8), (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (gotAddr "free", 8)] →
        x ∈ gl ps len m := fun h => List.mem_append_right _ h
      match i, h0, h8, hb with
      | 1, _, _, hb => cases hb; exact gm _ (mO List.mem_cons_self) (by simp)
      | 2, _, _, hb => cases hb; exact gm _ (mO (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp)
      | 3, _, _, hb =>
        cases hb; exact gm _ (mO (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (by simp)
      | 4, _, _, hb => cases hb; exact gm _ (mG (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp)
      | 5, _, _, hb =>
        cases hb; exact gm _ (mG (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (by simp)
      | 6, _, _, hb => cases hb; exact gm _ (mG List.mem_cons_self) (by simp)
      | 7, _, _, hb =>
        cases hb
        exact gm _ (mG (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (by simp)
    · rw [List.getElem?_append_right (by simpa using h8)] at hb
      exact hx _ _ _ hb
  · obtain rfl := List.mem_singleton.mp hi
    rw [hr] at hb
    cases hb
    exact h.resGot
  · obtain rfl := List.mem_singleton.mp hi
    exact ⟨by decide, by omega⟩

/-- The ghosts of the GOT slots stay. -/
theorem FreeG.got {l : List (BitVec 64 × Nat)} {d : MachineData} (h : FreeG rt σv m g1 l g d) (hG : GotG m g1) :
    GotG m g :=
  ⟨(h.same 18 (by decide) (by decide)).trans hG.g18, (h.same 19 (by decide) (by decide)).trans hG.g19,
    (h.same 20 (by decide) (by decide)).trans hG.g20, (h.same 57 (by decide) (by decide)).trans hG.g57⟩

/-- The alias of the stack argument. -/
theorem free_arg {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {ex : List (Nat × Nat)} (hrs : B.rs = rs1 ++ (57, 8) :: ex)
    (h17 : g' 17 = rspOf m - BitVec.ofNat 64 608) (h20 : g' 20 = off (rspOf m) 8) :
    (Sym.ptr 0 616).eval (B.envAt k g' d) = (B.envAt k g' d).base 6 + BitVec.ofInt 64 0 := by
  have hr : (B.envAt k g' d).regions = (rs1 ++ (57, 8) :: ex).map fun p => (g' p.1, p.2) := by
    show B.rs.map _ = _
    rw [hrs]
  show (B.envAt k g' d).base 0 + BitVec.ofInt 64 616 = _
  rw [Env.base_eq (b := g' 17) (n := 616) (by rw [hr]; rfl), Env.base_eq (r := 6) (b := g' 20) (n := 8) (by rw [hr]; rfl),
    h17, h20, show BitVec.ofInt 64 616 = BitVec.ofNat 64 608 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
    BitVec.sub_add_cancel]
  exact (BitVec.add_zero _).symm

/-- **The records, which the loop reads**, at `a`: bytes of the walk's view. -/
structure RecPre (S : Nat) (σv : RtState) (m : MachineData) (a : BitVec 64) (gg : Nat) (subs : List Nat)
    (cs : List Coset) : Prop where
  nw : NoWrap a (48 * cs.length)
  mine : ∀ i < 48 * cs.length, Mine [] σv S m (a + BitVec.ofNat 64 i)
  res : Apart a (48 * cs.length) (reg m .rdi) 24
  recs : RecsAt m.dmem a gg subs cs
  pos : ∀ x ∈ cs, 0 < x.r ∧ x.r < 2 ^ 64

/-- The live blocks after the first `j` frees. -/
@[expose] def liveAt (l : List (BitVec 64 × Nat)) (bl : List (BitVec 64 × Nat)) (j : Nat) : List (BitVec 64 × Nat) :=
  (bl.take j).foldl List.erase l

omit [Host] in
theorem liveAt_succ {l : List (BitVec 64 × Nat)} {j : Nat} (hj : j < bl.length) :
    liveAt l bl (j + 1) = (liveAt l bl j).erase bl[j] := by
  unfold liveAt
  rw [List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

omit [Host] in
theorem mem_foldl_erase {b : BitVec 64 × Nat} : ∀ (fr l : List (BitVec 64 × Nat)), b ∈ l → b ∉ fr →
    b ∈ fr.foldl List.erase l
  | [], _, h, _ => h
  | x :: fr, l, h, hn => mem_foldl_erase fr _ ((List.mem_erase_of_ne fun he => hn (by rw [he]; exact List.mem_cons_self)).mpr h)
      fun h' => hn (List.mem_cons_of_mem _ h')

omit [Host] in
theorem liveAt_mem {l : List (BitVec 64 × Nat)} (hn : bl.Nodup) {j : Nat} (hj : j < bl.length) (hl : bl[j] ∈ l) :
    bl[j] ∈ liveAt l bl j := by
  refine mem_foldl_erase _ _ hl fun h => ?_
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  rw [List.length_take] at hi
  rw [List.getElem_take] at he
  have := (List.Nodup.getElem_inj_iff hn).mp he
  omega

variable {a : BitVec 64} {gg : Nat} {subs : List Nat} {cs : List Coset} {cap : Nat}

/-- **In the loop**, before the free of block `j`. -/
structure LoopG (rt : Runtime) (σv σ : RtState) (m : MachineData) (g1 : Nat → BitVec 64) (a : BitVec 64)
    (cs : List Coset) (j : Nat) (l : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  free : FreeG rt σv m g1 (liveAt σ.live (cs.map Coset.blk) l) g d
  lt : j < cs.length
  g33 : g 33 = off a (48 * j)
  g62 : g 62 = BitVec.ofNat 64 (cs.length - j)
  g63 : g 63 = g 33 + BitVec.ofNat 64 32

omit [Host] in
/-- The record that the loop reads is the walk's to read. -/
theorem rec_mine (hR : RecPre S σv m a gg subs cs) {j : Nat} (hj : j < cs.length) :
    NoWrap (off a (48 * j)) 48 ∧ (∀ i < 48, Mine [] σv S m (off a (48 * j) + BitVec.ofNat 64 i)) ∧
      Apart (off a (48 * j)) 48 (reg m .rdi) 24 := by
  have hle : 48 * j + 48 ≤ 48 * cs.length := by omega
  obtain ⟨e2, e1, -⟩ := sub_range hR.nw hle (by decide)
  have hr := hR.res
  have hm := hR.mine
  refine ⟨e2, fun i hi => ?_, ?_⟩
  · rw [off, addr_add]
    exact hm _ (by omega)
  · unfold Apart at hr ⊢
    rw [e1]
    omega

theorem loop_std (h : FreePre rt S σv σ m ps len bl) (hc : c.rs = rs1 ++ [(57, 8), (33, 48)]) (hG : GotG m g1)
    (hR : RecPre S σv m a gg subs cs) {j l : Nat} (hL : LoopG rt σv σ m g1 a cs j l g st.data)
    (hA : At2 k m 608 (Out 608 [] σv S m) (Hp σv m) c P g st (rtRel σv.own)) : StdCut 608 9 [1] [] σv S m c g :=
  free_std h hc (hL.free.got hG) hA fun i b z hb => by
    match i, hb with
    | 0, hb =>
      cases hb
      obtain ⟨h1, h2, -⟩ := rec_mine hR hL.lt
      rw [hL.g33]
      exact ⟨by decide, h1, h2⟩

/-- **The next record**, or the first one, as region 8. -/
theorem loop_fresh (h : FreePre rt S σv σ m ps len bl) (hR : RecPre S σv m a gg subs cs) {j : Nat} (hj : j < cs.length)
    {d : MachineData} (hd : ∀ q, Mine [] σv S m q → d.dmem.get? q = m.dmem.get? q) {g' : Nat → BitVec 64}
    (h17 : g' 17 = rspOf m - BitVec.ofNat 64 608) (h5 : g' 5 = reg m .rdi) (h33 : g' 33 = off a (48 * j)) :
    Fresh2 m d (Out 608 [] σv S m) fL g' 8 := by
  obtain ⟨h1, h2, h3⟩ := rec_mine hR hj
  intro r hr b z hb
  have hlt : r < 9 := (List.getElem?_eq_some_iff.mp hb).1
  obtain rfl : r = 8 := by omega
  have hb : some (g' 33, 48) = some (b, z) := hb
  cases hb
  rw [h33]
  refine ⟨fun i hi => by rw [hd _ (h2 i hi)]; exact (h2 i hi).1, h1, fun r2 b2 z2 hne hb2 hrw => ?_,
    fun _ i hi => (h2 i hi).not_out h.ctx, fun h => by cases h⟩
  have hlt2 : r2 < 9 := (List.getElem?_eq_some_iff.mp hb2).1
  have h2' : r2 ∉ [2, 3, 4, 5, 6, 7, 8] := by
    rcases hrw with h | h
    · exact absurd (by decide) h
    · exact h
  match r2, hlt2, hb2 with
  | 0, _, hb2 =>
    have hb2 : some (g' 17, 616) = some (b2, z2) := hb2
    cases hb2
    rw [h17]
    refine apart_of_sep (Q := fun a => ¬scratchRet m S a) (by decide) (by decide) (fun i hi => (h2 i hi).2.2.1)
      fun i hi hn => hn ?_
    have := frame_in h.ctx (j := i) hi
    exact frame_stack h.ctx this.1 this.2
  | 1, _, hb2 =>
    have hb2 : some (g' 5, 24) = some (b2, z2) := hb2
    cases hb2
    rw [h5]
    exact h3
  | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ => simp at h2'

/-- The ghosts below 62 but the record's. -/
def keepF : List Nat := (List.range 62).filter (· ≠ 33)

/-- **An edge of the frees.** -/
theorem free_edge (h : FreePre rt S σv σ m ps len bl) (hG : GotG m g1) {l : List (BitVec 64 × Nat)}
    (hA : At2 k m 608 (Out 608 [] σv S m) (Hp σv m) c P g st (rtRel σv.own)) {M : Nat}
    (hstd : StdCut 608 M [1] [] σv S m c g) (hno : ∀ r, M ≤ r → (c.regions g)[r]? = none)
    (hF : FreeG rt σv m g1 l g st.data) {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    {B : Cut2} (hpc : st1.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)}
    (hok : edgeOk2 σs c B 8 Sy [(0, 0, 608)] = true) (hl : WriteOk M [1] c [(0, 0, 608)] = true)
    (hgk : GhostsKept σs [] keepF = true) {ex : List (Nat × Nat)} (hrs : B.rs = rs1 ++ (57, 8) :: ex)
    (hbd : B.bounds = []) (hal : ∀ q ∈ B.aliases, q = (.ptr 0 616, 6, 0) ∨ q.1.eval (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hcv : (c.dirty ++ [(0, 0, 608)]).all (covered σs [] c B) = true)
    (hfr : Fresh2 m st1.data (Out 608 [] σv S m) B (gOf σs (c.envAt k g st.data)) 8)
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hQ : FreeG rt σv m g1 l (gOf σs (c.envAt k g st.data)) st1.data →
      Q (gOf σs (c.envAt k g st.data)) st1.data) :
    ∃ g', At2 k m 608 (Out 608 [] σv S m) (Hp σv m) B Q g' st1 (rtRel σv.own) := by
  have gk : ∀ j < 62, j ≠ 33 → gOf σs (c.envAt k g st.data) j = g j := fun j h1 h2 =>
    ghostsKept_gOf hgk (by
      unfold keepF
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr h1, by simpa using h2⟩)
  obtain ⟨σ', hrt, hl'⟩ := hF.rt
  have hrt1 := rtOk_leaf h.ctx hA hstd hm (edgeOk2_within hok) hl hrt fun r hr b z h => by
    rw [show (c.envAt k g st.data).regions[r]? = none from hno r hr] at h; cases h
  have hF1 : FreeG rt σv m g1 l (gOf σs (c.envAt k g st.data)) st1.data :=
    ⟨(df_leaf hm).trans hF.df, fun j h1 h2 => (gk j h1 h2).trans (hF.same j h1 h2), σ', hrt1, hl'⟩
  refine ⟨_, hA.next (B := B) hm hpc hok hfr (fun q hq => ?_) (fun q hq => by rw [hbd] at hq; cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)) .inr) (hQ hF1)⟩
  rcases hal q hq with rfl | hq
  · exact free_arg hrs ((gk 17 (by decide) (by decide)).trans (base17 hA)) (hF1.got hG).g20
  · exact hq

omit [Host] in
/-- A comparison with zero. -/
theorem eq0 [Kraken.Labels] {env : Env} {y : Sym} : (SBool.cmp .eq .W64 y (.lit 0)).eval env = true ↔ y.eval env = 0#64 := by
  show (low .W64 (y.eval env) == low .W64 (BitVec.ofNat 64 0)) = true ↔ _
  rw [beq_iff_eq, low_W64, low_W64]

/-- **The loop's branch** after a record, or at its start: to the next record, or out. -/
theorem next_block (h : FreePre rt S σv σ m ps len bl) (hR : RecPre S σv m a gg subs cs) (hbl : bl = cs.map Coset.blk)
    (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 608 ≤ S) (hG : GotG m g1) :
    ∀ u j, cs.length - j = u → ∀ g st, At2 k m 608 (Out 608 [] σv S m) (Hp σv m) fL (LoopG rt σv σ m g1 a cs j j) g st
      (rtRel σv.own) → Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m 608 (Out 608 [] σv S m) (Hp σv m) fE
        (FreeG rt σv m g1 (liveAt σ.live bl cs.length)) g' st' (rtRel σv.own)) st
  | 0, j, hu, g, st, hA => absurd hA.p.lt (by omega)
  | u + 1, j, hu, g, st, hA => by
    have hL := hA.p
    have hstd := loop_std h rfl hG hR hL hA
    have hno : ∀ r, 9 ≤ r → (fL.regions g)[r]? = none := no_reg (by decide)
    have hj := hL.lt
    have hkeep : ∀ q, Mine [] σv S m q → st.data.dmem.get? q = m.dmem.get? q := fun q hq =>
      mine_kept h.ctx hA (by decide +kernel) hq
    obtain ⟨hnw, hmi, -⟩ := rec_mine hR hj
    have hb8 : (fL.envAt k g st.data).base 8 = off a (48 * j) := by
      rw [← hL.g33]; exact Env.base_eq (n := 48) rfl
    have ld : ∀ u < 6, (Sym.load 8 (8 * u) 8).eval (fL.envAt k g st.data) =
        BitVec.ofNat 64 ((recordW gg subs cs[j]).getD u 0) := fun u hu =>
      load_usize hb8 (ProverAsm.Bus.X64.UsizeAt.of_eq (hR.recs j hj u hu) fun i hi => by
        have := hmi (8 * u + i) (by omega)
        rw [← addr_add] at this
        exact hkeep _ this)
    obtain ⟨hr0, hr1⟩ := hR.pos cs[j] (List.getElem_mem hj)
    have hjb : j < bl.length := by rw [hbl, List.length_map]; exact hj
    have hbj : bl[j] = cs[j].blk := by simp [hbl]
    have cap0 : (SBool.cmp .eq .W64 (.load 8 24 8) (.lit 0)).eval (fL.envAt k g st.data) = true → False := fun hc => by
      have := (eq0.mp hc).symm.trans (ld 3 (by decide))
      have := congrArg BitVec.toNat this
      rw [show (recordW gg subs cs[j]).getD 3 0 = cs[j].r from rfl,
        show (BitVec.ofNat 64 cs[j].r).toNat = cs[j].r by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1]] at this
      have h0 : (0#64).toNat = 0 := rfl
      omega
    refine At2.walk hp hA (cuts := cutsF) (jt := jtF) wFL ⟨trivial, trivial, rfl, trivial⟩ ?_
    refine ⟨fun st1 ⟨_, hc1, _⟩ => (cap0 hc1.2.1).elim, fun st1 ⟨_, hc1, _⟩ => (cap0 hc1.2.1).elim,
      fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
    have hdi : reg st1.data .rdi = cs[j].q := by
      refine (hm.regs .rdi (.load 8 32 8) rfl).trans ((ld 4 (by decide)).trans ?_)
      show BitVec.ofNat 64 cs[j].q.toNat = _
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hF := hL.free
    rw [← hbl] at hF
    obtain ⟨σ1, hrt, hl⟩ := hF.rt
    have hblm : cs[j].blk ∈ bl := by rw [← hbj]; exact List.getElem_mem hjb
    refine (free_held h.ctx h.al hSr hfree hA hstd hno hF.df hrt (p := cs[j].q) (n := 8 * cs[j].r)
      (by rw [hl]; have := liveAt_mem h.nodup hjb (h.live _ (List.getElem_mem hjb)); rwa [hbj] at this)
      (h.own _ hblm) hm hpc (B := fR) rfl rfl hdi (σs := []) (lim := [(0, 0, 608)]) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) rfl rfl (P' := LoopG rt σv σ m g1 a cs j (j + 1))
      fun d2 σ' hdf2 hrt2 hl2 => ⟨⟨hdf2, hF.same, σ', hrt2, by
        rw [← hbl, liveAt_succ hjb, hbj, hl2, hl]; rfl⟩, hj, hL.g33, hL.g62, hL.g63⟩).bind fun st2 ⟨g2, hA2⟩ => ?_
    -- after the free
    have hL2 := hA2.p
    have hF2 := hL2.free
    rw [← hbl] at hF2
    have hstd2 := loop_std h rfl hG hR hL2 hA2
    have hno2 : ∀ r, 9 ≤ r → (fR.regions g2)[r]? = none := no_reg (by decide)
    have hpred : (Sym.bin .sub .W64 (.var 62) (.lit 1)).eval (fR.envAt k g2 st2.data) =
        BitVec.ofNat 64 (cs.length - (j + 1)) := by
      show g2 62 - BitVec.ofNat 64 1 = _
      rw [hL2.g62, show cs.length - j = cs.length - (j + 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
    have hcs64 : cs.length < 2 ^ 64 := by have := hR.nw; unfold NoWrap at this; omega
    refine At2.walk hp hA2 (cuts := cutsF) (jt := jtF) wFR ⟨trivial, trivial, trivial⟩ ?_
    refine ⟨fun st3 ⟨hm3, hc3, hpc3⟩ => ?_, fun st3 ⟨hm3, hc3, hpc3⟩ => ?_, trivial⟩
    · have h0 := congrArg BitVec.toNat ((eq0.mp hc3.1).symm.trans hpred)
      rw [show (BitVec.ofNat 64 (cs.length - (j + 1))).toNat = cs.length - (j + 1) by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]] at h0
      have h0' : BitVec.toNat (0 : BitVec 64) = 0 := rfl
      have h0'' : (0#64).toNat = 0 := rfl
      have he : j + 1 = cs.length := by omega
      rw [he] at hF2
      exact .done _ (free_edge h hG hA2 hstd2 hno2 hF2 hm3 (B := fE) hpc3 (σs := []) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (ex := []) rfl rfl (fun q hq => .inl (List.mem_singleton.mp hq))
        (by decide +kernel) (fresh2_none (by decide)) id)
    · have hne : cs.length - (j + 1) ≠ 0 := fun h0 => by
        rw [h0] at hpred
        have hc := (eq0.mpr hpred).symm.trans hc3.1
        cases hc
      have hj' : j + 1 < cs.length := by omega
      have e33 : g2 33 + BitVec.ofNat 64 48 = off a (48 * (j + 1)) := by
        rw [hL2.g33, off, addr_add]; rfl
      have b17 : g2 17 = rspOf m - BitVec.ofNat 64 608 := base17 hA2
      have b5 : g2 5 = reg m .rdi := hA2.fixed.regs .rdi
      have hkeep2 : ∀ q, Mine [] σv S m q → st3.data.dmem.get? q = m.dmem.get? q := fun q hq =>
        (hm3.sameOutside_within hA2.wf (lim := []) (by decide +kernel) q fun ⟨_, hx, _⟩ => by cases hx).trans
          (mine_kept h.ctx hA2 (by decide +kernel) hq)
      have hE := free_edge h hG hA2 hstd2 hno2 hF2 hm3 (B := fL) hpc3
        (σs := [(33, .bin .add .W64 (.var 33) (.lit 48)), (63, .bin .add .W64 (.var 63) (.lit 48)),
          (62, .bin .sub .W64 (.var 62) (.lit 1))]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (ex := [(33, 48)]) rfl rfl
        (fun q hq => (List.mem_cons.mp hq).imp id fun hq => by
          obtain rfl := List.mem_singleton.mp hq
          show g2 63 + BitVec.ofNat 64 48 = (fL.envAt k _ st3.data).base 8 + BitVec.ofNat 64 32
          rw [Env.base_eq (b := g2 33 + BitVec.ofNat 64 48) (n := 48) rfl, hL2.g63]
          ac_rfl)
        (by decide +kernel) (loop_fresh h hR hj' hkeep2 b17 b5 e33)
        (Q := LoopG rt σv σ m g1 a cs (j + 1) (j + 1)) fun hF3 => ⟨by rw [← hbl]; exact hF3, hj', e33, hpred, by
          show g2 63 + BitVec.ofNat 64 48 = g2 33 + BitVec.ofNat 64 48 + BitVec.ofNat 64 32
          rw [hL2.g63]
          ac_rfl⟩
      obtain ⟨g3, hA3⟩ := hE
      exact next_block h hR hbl hp hfree hSr hG u (j + 1) (by omega) g3 st3 hA3

/-- **From 729 to 752**: the vector of the rows built is on the frame, and the blocks of the sub-blocks' rows are freed. -/
theorem frees_run (h : FreePre rt S σv σ m ps len bl) (hR : RecPre S σv m a gg subs cs) (hbl : bl = cs.map Coset.blk)
    (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 608 ≤ S) (hG : GotG m g1) (h41 : g1 41 = a)
    (h52 : g1 52 = BitVec.ofNat 64 cs.length)
    (hA : At2 k m 608 (Out 608 [] σv S m) (Hp σv m) fA (FreeG rt σv m g1 σ.live) g st (rtRel σv.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m 608 (Out 608 [] σv S m) (Hp σv m) fE
      (FreeG rt σv m g1 (liveAt σ.live bl cs.length)) g' st' (rtRel σv.own)) st := by
  have hF := hA.p
  have hstd := free_std h (ex := []) rfl (hF.got hG) hA fun i b z hb => by simp at hb
  have hno : ∀ r, 8 ≤ r → (fA.regions g)[r]? = none := no_reg (by decide)
  have e52 : (Sym.var 52).eval (fA.envAt k g st.data) = BitVec.ofNat 64 cs.length :=
    (hF.same 52 (by decide) (by decide)).trans h52
  have e41 : g 41 = a := (hF.same 41 (by decide) (by decide)).trans h41
  have b17 : g 17 = rspOf m - BitVec.ofNat 64 608 := base17 hA
  have b5 : g 5 = reg m .rdi := hA.fixed.regs .rdi
  have hcs64 : cs.length < 2 ^ 64 := by have := hR.nw; unfold NoWrap at this; omega
  refine At2.walk hp hA (cuts := cutsF) (jt := jtF) wFA ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have h0 := congrArg BitVec.toNat (((zero_test (.var 52) hc.1).mp rfl).symm.trans e52)
    rw [show (BitVec.ofNat 64 cs.length).toNat = cs.length by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcs64]] at h0
    have h0' : BitVec.toNat (0 : BitVec 64) = 0 := rfl
    have h0'' : (0#64).toNat = 0 := rfl
    have he : cs.length = 0 := by omega
    exact .done _ (free_edge h hG hA hstd hno (l := liveAt σ.live bl cs.length) (by rw [he]; exact hF) hm (B := fE) hpc
      (σs := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex := []) rfl rfl
      (fun q hq => .inl (List.mem_singleton.mp hq)) (by decide +kernel) (fresh2_none (by decide)) id)
  · have hne : 0 < cs.length := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at e52
      have hc := ((zero_test (.var 52) hc.1).mpr e52)
      cases hc
    have e33 : g 41 = off a (48 * 0) := by
      rw [e41, off, Nat.mul_zero]
      exact (BitVec.add_zero a).symm
    have hkeep : ∀ q, Mine [] σv S m q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq =>
      mine_leaf h.ctx hA (by decide +kernel) hm (lim := [(0, 0, 608)]) (by decide +kernel) (by decide +kernel) hq
    obtain ⟨g2, hA2⟩ := free_edge h hG hA hstd hno hF hm (B := fL) hpc
      (σs := [(33, .var 41), (63, .bin .add .W64 (.var 41) (.lit 32)), (62, .var 52)]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (ex := [(33, 48)]) rfl rfl
      (fun q hq => (List.mem_cons.mp hq).imp id fun hq => by
        obtain rfl := List.mem_singleton.mp hq
        show g 41 + BitVec.ofNat 64 32 = (fL.envAt k _ st1.data).base 8 + BitVec.ofNat 64 32
        rw [Env.base_eq (b := g 41) (n := 48) rfl])
      (by decide +kernel) (loop_fresh h hR hne hkeep b17 b5 e33)
      (Q := LoopG rt σv σ m g1 a cs 0 0) fun hF3 => ⟨by exact hF3, hne, e33, e52, rfl⟩
    exact next_block h hR hbl hp hfree hSr hG _ 0 rfl g2 st1 hA2

/-- **From 752 to 756**: the block of the records is freed. -/
theorem recs_run (h : FreePre rt S σv σ m ps len [(a, 48 * cap)]) (hp : Placed code k) (hfree : FreeSpec rt Sr)
    (hSr : Sr + 608 ≤ S) (hG : GotG m g1) (h41 : g1 41 = a) (h42 : g1 42 = BitVec.ofNat 64 cap)
    (hc0 : 0 < cap) (hc1 : cap < 2 ^ 64)
    (hA : At2 k m 608 (Out 608 [] σv S m) (Hp σv m) fE (FreeG rt σv m g1 σ.live) g st (rtRel σv.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m 608 (Out 608 [] σv S m) (Hp σv m) fZ
      (FreeG rt σv m g1 (σ.live.erase (a, 48 * cap))) g' st' (rtRel σv.own)) st := by
  have hF := hA.p
  have hstd := free_std h (ex := []) rfl (hF.got hG) hA fun i b z hb => by simp at hb
  have hno : ∀ r, 8 ≤ r → (fE.regions g)[r]? = none := no_reg (by decide)
  have e42 : (Sym.var 42).eval (fE.envAt k g st.data) = BitVec.ofNat 64 cap :=
    (hF.same 42 (by decide) (by decide)).trans h42
  obtain ⟨σ1, hrt, hl⟩ := hF.rt
  refine At2.walk hp hA (cuts := cutsF) (jt := jtF) wFE ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h0 := congrArg BitVec.toNat ((eq0.mp hc.1).symm.trans e42)
    rw [show (BitVec.ofNat 64 cap).toNat = cap by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc1]] at h0
    have h0' : BitVec.toNat (0 : BitVec 64) = 0 := rfl
    have h0'' : (0#64).toNat = 0 := rfl
    omega
  · exact free_held h.ctx h.al hSr hfree hA hstd hno hF.df hrt (p := a) (n := 48 * cap)
      (by rw [hl]; exact h.live _ List.mem_cons_self) (h.own _ List.mem_cons_self) hm hpc (B := fZ) rfl rfl
      ((hm.regs .rdi (.var 41) rfl).trans ((hF.same 41 (by decide) (by decide)).trans h41)) (σs := [])
      (lim := [(0, 0, 608)]) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) rfl rfl
      fun d2 σ' hdf2 hrt2 hl2 => ⟨hdf2, hF.same, σ', hrt2, by rw [hl2, hl]⟩

end

#guard_axioms frees_run
#guard_axioms recs_run

end

end ProverAsm.Commit.X64.Rows
