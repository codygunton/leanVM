module

public import ProverAsm.Bus.X64.Products.BL.Loop
public import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Spec
public import ProverAsm.Runtime.Sites.NextLevelSite

/-!
# `gkr::prove_products_with`: `BL`'s `next_level` dispatch (directives 704 to 853)

- `Callees.nextLevelJob`: `next_level`'s job's contract (`NextLevelJobSpec`), which `nextLevelJob_spec`
  proves from `products_into`'s and `memcpy`'s with the trampoline placed;
- `dispView`: the chunks' view the closure's environment holds (`envW`, from the local area `L`):
  `next` the destination, `512` the width, the full rows the length, the chain to the current level;
  `dispView_ok`: `NextLevelJobSpec`'s hypotheses on it (`NextOk`); `dispView_inv`: the job's
  invariant (`NextInv`) from the words in place on the stack, the destination mapped and apart from
  the stack, the level's scalars and the constants;
- `known_usize`: a word a cut knows in its local area (region 8, ghost 24).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **`next_level`'s job's contract** from the callees': `products_into`'s and `memcpy`'s, each on a
stack below the trampoline's frame within the jobs' (`nextLevelJob_spec`), the trampoline placed. -/
theorem _root_.ProverAsm.Bus.X64.Products.Callees.nextLevelJob [Host] {k : Nat}
    (hp : Placed ProverX64V3Clmul.Bus.NextLevelClosure0Closure0.code k) {R enc rt F X cell dtp}
    (h : Callees R enc rt F X cell dtp) (hpi : F.productsInto + 12376 ≤ F.job)
    (hm : F.memcpy + 12376 ≤ F.job) : NextLevelJobSpec rt F.job dtp cell :=
  NextLevelTramp.nextLevelJob_spec hp h.productsInto h.memcpy hpi hm rt dtp cell

/-- **The dispatch's chunks' view** (`envW`) from the local area `L`: the job's data at `L + 992`,
holding `w0 = L + 2336`, whose word 8 is the view `v = L + 1808` (the destination `dst`, the width
`512`, the length `len`); the chain `w0 → L + 2944 → L + 1728`, the current level's pointer `cp` and
length `n` there. -/
def dispView (L dst : BitVec 64) (len : Nat) (cp : BitVec 64) (n : Nat) : ChunksView :=
  { data := off L 992, w0 := off L 2336, v := off L 1808, dst := dst, width := 512, len := len,
    chain := [(off L 2336, (off L 2944).toNat), (off L 2944, (off L 1728).toNat), (off L 1728, cp.toNat),
      (off (off L 1728) 8, n)] }

/-- **`NextLevelJobSpec`'s hypotheses** on the dispatch's view of the level `cur`, its full rows the
length. -/
theorem dispView_ok [Kraken.Labels] {L dst cp : BitVec 64} {cur : List E} {inputs : BitVec 64 → Prop}
    (hnw : NoWrap (off L 1728) 16) (hro : ∀ p, inputs p → ¬RodataBytes p) (hal : dst.toNat % 8 = 0)
    (hsmall : 24 * cur.length < 2 ^ 63) :
    NextOk (dispView L dst (cur.length / 4) cp cur.length) (off L 2944) (off L 1728) cp cur inputs :=
  ⟨rfl, hnw, hro, rfl, hal, rfl, hsmall⟩

/-- **The job's invariant at the dispatch** (`NextInv`, its inputs the level's scalars): the view's
words in place, each in the stack `Stk`, which misses the destination; the destination mapped and
ending below `2^64` (`hend`: every live block does, user decision 5); `w0`'s and `v`'s words not
wrapping around; the constants in place; the level at `cp`; the destination apart from the level's
scalars and the constants. -/
theorem dispView_inv [Kraken.Labels] {d : DataMem} {L dst cp : BitVec 64} {cur : List E} {len : Nat}
    {Stk : BitVec 64 → Prop}
    (hw : ∀ w ∈ (dispView L dst len cp cur.length).words,
      WordAt d w.1 8 w.2 ∧ w.1.toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, Stk (w.1 + BitVec.ofNat 64 i))
    (hS : ∀ x, Stk x → ¬InRange dst (24 * len) x)
    (hmap : Mapped d dst (24 * len)) (hend : dst.toNat + 24 * len < 2 ^ 64)
    (hw0 : NoWrap (off L 2336) 16) (hv : NoWrap (off L 1808) 24) (hrod : RodataIn d) (hes : EsAt d cp cur)
    (hap : ∀ p, InRange cp (24 * cur.length) p ∨ RodataBytes p → ¬InRange dst (24 * len) p) :
    NextInv (dispView L dst len cp cur.length) cp cur (InRange cp (24 * cur.length)) d :=
  ⟨⟨fun w hw' => ⟨(hw w hw').1, (hw w hw').2.1, fun i hi => hS _ ((hw w hw').2.2 i hi)⟩, hmap, hend,
      show (0 : Nat) < 512 by decide, hw0, hv⟩,
    hrod, reads_esAt hes, hap⟩

/-- **A word a cut knows in its local area** (region 8, its base ghost 24): the word at `o` holds the
value's `usize`. -/
theorem known_usize [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz Out H c P g st) {n : Nat}
    (h8 : c.rs[8]? = some (24, n)) {o : Nat} {v : Sym} (hw : (⟨8, o, 8, v⟩ : Write) ∈ c.words) :
    UsizeAt st.data.dmem (off (g 24) o) (v.eval (c.envAt k g st.data)).toNat :=
  usizeAt_of_bytes fun i hi => by
    have := hA.m.known _ hw i hi
    rw [Env.base_eq (R.regions_some h8 : (c.regions g)[8]? = some (g 24, n))] at this
    rw [off, addr_add]
    exact this

/-- **At the dispatch** (from `c704` on): the loop's facts with `next`'s block (`XN`), the current
level of more than `8191` scalars (the code's branch at `c678`), `next`'s length (ghost 85) its full
rows and the tail's. -/
structure XD (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (t : Fin 3) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  xn : XN σ0 m0 T lines a t σ g d
  big : 8192 ≤ (g 62).toNat
  len : (g 85).toNat = (g 62).toNat / 4 + (g 84).toNat

theorem ok678 : ∀ t < 3, ((run code jumpTargets stops (c678 t).i (c678 t).S).getD []).all (fun l =>
    l.stop != .at 704 || (edgeOk2 (σOf [] (c678 t) (c704 t) l.S) (c678 t) (c704 t) 25 l.S [(8, 992, 2952)] &&
      σOf [] (c678 t) (c704 t) l.S == [(85, nxV)] &&
      decide (l.conds.getLast? = some ((SBool.cmp .ult .W64 (.var 62) (.lit 8191)).or
        (SBool.cmp .eq .W64 (.var 62) (.lit 8191)), false)))) = true
  | 0, _ => ok678_0
  | 1, _ => ok678_1
  | 2, _ => ok678_2
  | _ + 3, h => absurd h (by omega)

/-- A leaf's last condition holds. -/
theorem condsOk_last [Kraken.Labels] {env : Env} :
    ∀ {cs : List (SBool × Bool)} {c : SBool × Bool}, cs.getLast? = some c → CondsOk env cs → c.1.eval env = c.2
  | [], _, h, _ => by cases h
  | [_], _, h, hc => by cases h; exact hc.1
  | _ :: c'' :: cs, _, h, hc => condsOk_last (cs := c'' :: cs) (by simpa [List.getLast?_cons_cons] using h) hc.2

/-- **The dispatch's branch**: `|cur|` (ghost 62) not below `8192`. -/
theorem big62 [Kraken.Labels] {env : Env}
    (h : ((SBool.cmp .ult .W64 (.var 62) (.lit 8191)).or (SBool.cmp .eq .W64 (.var 62) (.lit 8191))).eval env =
      false) : 8192 ≤ (env.vars 62).toNat := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.or_eq_false_iff] at h
  obtain ⟨h1, h2⟩ := h
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
    show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl] at h1
  have h3 : (env.vars 62).toNat ≠ 8191 := fun e => by
    rw [show env.vars 62 = 8191#64 from BitVec.eq_of_toNat_eq e] at h2
    exact absurd h2 (by decide)
  omega

/-- An address `o ≤ 3120` bytes into the local area: its value. -/
theorem loc_off {m0 : MachineData} {l : BitVec 64} (hl : LocOk m0 l) {o : Nat} (ho : o ≤ 3120) :
    (off l o).toNat = l.toNat + o := by
  have := (rspOf m0).isLt
  have := hl.2.1
  unfold off
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A word a standard cut knows in its local area** at `o`, with the value `x`: in place, not
wrapping around, its bytes on the stack. -/
theorem loc_word (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {c : Cut2} (hcs : Std c) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H c P g st) (hb : Base m0 g st.data) {o : Nat} {v : Sym} {x : Nat}
    (hw : (⟨8, o, 8, v⟩ : Write) ∈ c.words) (hq : StackLim (8, o, o + 8) = true)
    (hv : (v.eval (c.envAt k g st.data)).toNat = x) :
    WordAt st.data.dmem (off (g 24) o) 8 x ∧ (off (g 24) o).toNat + 8 ≤ 2 ^ 64 ∧
      ∀ i < 8, scratchRet m0 S (off (g 24) o + BitVec.ofNat 64 i) := by
  have h8 : c.rs[8]? = some (24, 3072) := by
    obtain ⟨t, ht⟩ := hcs.rs
    rw [ht]
    rfl
  have ho : o + 8 ≤ 3072 := by simpa [StackLim] using hq
  have hl := hb.loc
  have := (rspOf m0).isLt
  have := hl.2.1
  have ht := loc_off hl (o := o) (by omega)
  refine ⟨hv ▸ wordAt_of_usizeAt (known_usize hA h8 hw), by omega, fun i hi => ?_⟩
  refine E.stackLim_scratch (k := k) hpre hS hcs hA.fixed hb (lim := [(8, o, o + 8)])
    (fun q hq' => by rw [List.mem_singleton.mp hq']; exact hq)
    ⟨_, List.mem_singleton_self _, g 24, 3072, R.regions_some h8, ?_⟩
  have e : (off (g 24) o + BitVec.ofNat 64 i).toNat = (g 24).toNat + o + i := by
    rw [off, addr_add, ← off]
    have := loc_off hl (o := o + i) (by omega)
    omega
  dsimp only
  omega

/-- **`XN` across writes to the stack and off the heap but for the pool's** (`HeapFree`), from the
cut's runtime facts (`RtBP`), under ghosts `g'` that keep its (44, 58, 60, 61, 62, 72, 84, the clones', the earlier trees'
layers'). -/
theorem XN.frameF (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Fin 3}
    {Pl : RtState → DataMem → Prop} {σ : RtState}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (hB : RtBP rt S σ0 m0 T sc a t.val Pl σ g d)
    (h : XN σ0 m0 T sc.lines a t σ g d)
    (hg : ∀ j, (j = 44 ∨ j = 58 ∨ j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 72 ∨ j = 84 ∨ (∃ t, j = E.blkG t) ∨
      (111 ≤ j ∧ j < 120)) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x ∨ HeapFree σ0 m0 T sc a x) :
    XN σ0 m0 T sc.lines a t σ g' d' := by
  have hH : ∀ y, (RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y) → ¬W y := fun y hy hr =>
    (hR y hr).elim (rtMemT_not_stack hpre hy) fun ho => ho.not_heap hy
  have hN : ∀ y, RtMem σ0 T sc.lines m0.dmem y → ¬W y := fun y hy => hH y (.inl hy)
  have hF : ∀ y, InRegions (freedB a) y → ¬W y := fun y hy => hH y (.inr hy)
  have e44 := hg 44 (.inl rfl)
  have e58 := hg 58 (.inr (.inl rfl))
  have e60 := hg 60 (.inr (.inr (.inl rfl)))
  have e61 := hg 61 (.inr (.inr (.inr (.inl rfl))))
  have e62 := hg 62 (.inr (.inr (.inr (.inr (.inl rfl)))))
  have e72 := hg 72 (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  have e84 := hg 84 (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have hgo : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120) ∨ j = 44) → g' j = g j := fun j hj => by
    rcases hj with hj | hj | rfl
    · exact hg j (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hj))))))))
    · exact hg j (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hj))))))))
    · exact e44
  have hhdr : hdrL g' = hdrL g := by rw [hdrL, hdrL, e44, e58]
  have hnew := h.loop.built.2.1
  have hword : ∀ {o v : Nat}, o + 8 ≤ 24 → UsizeAt d.dmem (off (hdrL g) o) v → UsizeAt d'.dmem (off (hdrL g) o) v :=
    fun {o v} ho hu => R.UsizeAt.keep hu hs fun i hi => by
      rw [off, addr_add, (h.loop.hdr (i := o + i) (by omega)).2]
      exact ((hnew.2.2 _ (h.loop.hdr (i := o + i) (by omega)).1).1).elim (hN _) fun h => hF _ (taken_freed h)
  have hnb := h.next
  refine ⟨⟨by rw [e44, e58]; exact h.loop.built.keep hs hk hN hF, by rw [e58]; exact h.loop.even,
      by rw [e72, e58]; exact h.loop.next, by rw [e72]; exact h.loop.le,
      XSep.frameT hpre hB h.loop.built h.loop.sep hgo hs hR⟩,
    ⟨by rw [hhdr, e61]; exact hword (by decide) h.cur.1, by rw [hhdr, e62]; exact hword (by decide) h.cur.2.1,
      by rw [e84, e62]; exact h.cur.2.2⟩, ?_⟩
  simp only [NextBlk] at hnb ⊢
  rw [e60, e61, e62, e84]
  exact ⟨hnb.1, hnb.2.1.kept hk, hnb.2.2.1, hnb.2.2.2.1,
    fun b hb => hnb.2.2.2.2 b (OldBlk.frameT hpre hB h.loop.built hs hR ((OldBlk.congr hgo).mp hb))⟩

/-- **`XN` across writes to the stack and off the heap** (`OffHeap`, `XN.frameF`). -/
theorem XN.frameT (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Fin 3} {σ : RtState}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (hB : RtB rt S σ0 m0 T pool wp cell sc a t.val σ g d)
    (h : XN σ0 m0 T sc.lines a t σ g d)
    (hg : ∀ j, (j = 44 ∨ j = 58 ∨ j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 72 ∨ j = 84 ∨ (∃ t, j = E.blkG t) ∨
      (111 ≤ j ∧ j < 120)) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x ∨ OffHeap σ0 m0 T pool wp cell sc a x) :
    XN σ0 m0 T sc.lines a t σ g' d' :=
  h.frameF hpre hB hg hs hk fun x hx => (hR x hx).imp_right OffHeap.free

/-- **`XN` across writes to the stack** (`XN.frameT`). -/
theorem XN.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Fin 3} {σ : RtState}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (hB : RtB rt S σ0 m0 T pool wp cell sc a t.val σ g d)
    (h : XN σ0 m0 T sc.lines a t σ g d)
    (hg : ∀ j, (j = 44 ∨ j = 58 ∨ j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 72 ∨ j = 84 ∨ (∃ t, j = E.blkG t) ∨
      (111 ≤ j ∧ j < 120)) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x) : XN σ0 m0 T sc.lines a t σ g' d' :=
  h.frameT hpre hB hg hs hk fun x hx => .inl (hR x hx)

omit [Host] in
/-- **`next`'s length** (`nxV`, ghost 85) for a level below `2^60` scalars, the tail's flag at most
one: the full rows and the tail's, which `next`'s capacity holds. -/
theorem nxV_toNat [Kraken.Labels] (env : Env) (hn : (env.vars 62).toNat < 2 ^ 60) (hne : (env.vars 84).toNat ≤ 1) :
    (nxV.eval env).toNat = (env.vars 62).toNat / 4 + (env.vars 84).toNat := by
  have hc := capS_toNat env hn hne
  have h2 : shiftCount .W64 (BitVec.ofNat 64 2) = 2 := by decide
  obtain ⟨X, hX⟩ : ∃ X, X = (Sym.bin .add .W64 fullS neS).eval env := ⟨_, rfl⟩
  have hx : X.toNat = (env.vars 62).toNat / 4 + (env.vars 84).toNat := by
    rw [hX]
    simp only [fullS, neS, nL, Sym.eval, BinOp.apply, low_W64, ext_W64, h2, BitVec.toNat_add]
    rw [show ((env.vars 62).ushiftRight 2).toNat = (env.vars 62).toNat / 2 ^ 2 from by
      rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]]
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl
  have e : nxV.eval env = if (!(low .W64 X).ult (low .W64 (capS.eval env))) = true then capS.eval env else X := by
    rw [hX]; rfl
  rw [e, low_W64, low_W64]
  by_cases hlt : X.ult (capS.eval env) = true
  · rw [hlt]
    exact hx
  · have hge : (capS.eval env).toNat ≤ X.toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt
      omega
    have hc' : (!X.ult (capS.eval env)) = true := by simpa using hlt
    simp only [hc', ↓reduceIte]
    omega

/-- **The level's length** (ghost 62) is below `2^60`: its buffer's `24` bytes a scalar do not wrap. -/
theorem XN.len60 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Fin 3}
    {σ : RtState} {g : Nat → BitVec 64} {d : MachineData} (h : XN σ0 m0 T sc.lines a t σ g d) :
    (g 62).toNat < 2 ^ 60 := by
  have hlvD : (g 58).toNat ≤ a.D := by have := h.loop.next; have := h.loop.le; omega
  obtain ⟨lc, ⟨cap, q, -, -, h16, hle, -, hblk⟩, -⟩ := h.loop.built.2.2 _ hlvD
  rw [← UsizeAt.unique h16 h.cur.2.1]
  rcases hblk with hc | ⟨-, hn' | ht⟩
  · omega
  · have := hn'.2.1; unfold NoWrap at this; omega
  · have := (region_ok hpre (show (q, 24 * cap) ∈ a.regions m0 by
      simp only [ProductsArgs.regions, List.mem_append]; exact .inr ht)).1
    unfold NoWrap at this; omega

/-- **`c678 → c704`**, the dispatch's branch (`|cur| > 8191`): the closure's environment written
(`envW`), `next`'s length (ghost 85); `XD`. -/
theorem c678_c704 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (t : Fin 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c678 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val (XN σ0 m0 T sc.lines a t) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c678 t.val).i (c678 t.val).S).getD [])
    (hstop : l.stop = .at 704) {st' : MachineState} (hm : Match ((c678 t.val).envAt k g st.data) l.S st'.data)
    (hc : CondsOk ((c678 t.val).envAt k g st.data) l.conds) (hpc : st'.pc = Host.addrOf (k + (c704 t.val).i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c704 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val (XD σ0 m0 T sc.lines a t) g d)
      (gOf (σOf [] (c678 t.val) (c704 t.val) l.S) ((c678 t.val).envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hpb := hA.p.2
  have hAs : Std (c678 t.val) := cB_std
  have hBs : Std (c704 t.val) := cB_std
  let env := (c678 t.val).envAt k g st.data
  have hok' := List.all_eq_true.mp (ok678 t.val t.isLt) l hl
  rw [hstop] at hok'
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok'
  obtain ⟨⟨hok, hσ⟩, hcond⟩ := hok'
  have h85 : ∀ q ∈ σOf [] (c678 t.val) (c704 t.val) l.S, q.1 = 85 := fun q hq => by
    rw [hσ, List.mem_singleton] at hq
    rw [hq]
  have hkeys : KeepsBase (σOf [] (c678 t.val) (c704 t.val) l.S) = true := by
    unfold KeepsBase
    rw [List.all_eq_true]
    intro q hq
    rw [h85 q hq]
    rfl
  have hbig : 8192 ≤ (g 62).toNat := big62 (condsOk_last hcond hc)
  have hout : ∀ j, j ≠ 85 → gOf (σOf [] (c678 t.val) (c704 t.val) l.S) env j = g j := fun j hj =>
    gOf_out (fun q hq => by rw [h85 q hq]; exact Ne.symm hj) env
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env [(8, 992, 2952)] x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hA.fixed hb (by decide) h
  have hb' : Base m0 (gOf (σOf [] (c678 t.val) (c704 t.val) l.S) env) st'.data :=
    Base.next (fun j hj => gOf_base hkeys hj) hb (hm.df.trans hb.df)
  refine pstep hpre hS hAs hBs hA hm hpc hok hkeys (fun q hq => ?_)
    (fresh2_none (Nat.le_of_eq (rfl : (c704 t.val).rs.length = 25)))
    (fun q hq => ?_) (fun q hq => ?_)
    (PB.stack hpre hpb hb' (fun j hj => hout j (by rcases hj with rfl | rfl | ⟨t', rfl⟩ | hj | hj <;>
        first | decide | (fin_cases t' <;> decide) | omega)) hso hk hR
      fun σ hB hxn => ⟨hxn.stack hpre hB (fun j hj => hout j (by
        rcases hj with h | h | h | h | h | h | h | ⟨t', rfl⟩ | h <;> first | omega | (fin_cases t' <;> decide)))
        hso hk hR, by rw [hout 62 (by decide)]; exact hbig, by
        have e85 : gOf (σOf [] (c678 t.val) (c704 t.val) l.S) env 85 = nxV.eval env := by rw [hσ]; rfl
        rw [e85, hout 62 (by decide), hout 84 (by decide)]
        exact nxV_toNat env (hxn.len60 hpre) (by show (g 84).toNat ≤ 1; have := hxn.cur.2.2; split at this <;> omega)⟩)
  · simp only [show (c678 t.val).dirty.tail = [(24, 0, 1)] from rfl, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inr fun x h => .inl (R.task_dirty (R.cut3_task g) (R.cut3_task _)
        (show (24, 0, 1) ∈ [(0, 0, 48), (24, 0, 1)] by simp) (hout taskG (by decide)) h)
    · exact .inl rfl
  · simp [c704, dispC, cB, cut3, cut2] at hq
  · exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [c704, dispC, cB, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)

/-- **A cut's dirty `IN_TASK` byte is no constant's** (`rodata_task`): its dirty ranges past the frame
`IN_TASK`'s byte alone, its region 24. -/
theorem task_not_rodata (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {c : Cut2}
    {g : Nat → BitVec 64} {d : MachineData} (hdt : c.dirty.tail = [(24, 0, 1)])
    (htask : (c.regions g)[24]? = some (g taskG, 1)) (hgt : g taskG = sc.tbs 0 + dtpoff) :
    ∀ x, InLim (c.envAt k g d) c.dirty.tail x → ¬RodataBytes x := by
  intro x hx
  rw [hdt] at hx
  obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := hx
  obtain rfl := List.mem_singleton.mp hq
  change (c.regions g)[24]? = some (b, sz) at hrb
  rw [htask] at hrb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
  obtain rfl : x = g taskG := BitVec.eq_of_toNat_eq (by dsimp only at h1 h2; omega)
  rw [hgt]
  exact rodata_task hpre

/-- **The dispatch's view of the current level** at a cut of tree `t` (facts `X`, giving `XN`) whose
words hold the closure's environment (`envW`), the level's full rows positive: the level `cur` at
ghost 61, of length ghost 62, `build_layers`' stored level; `NextLevelJobSpec`'s hypotheses on the
view (`NextOk`) and the job's invariant (`NextInv`), its inputs the level's scalars; the level's and
the destination's bytes memory a call may change at the entry or a block it may free. `hend`:
`next`'s block ends below `2^64` (every live block does, user decision 5); `hdt`: the cut's dirty
ranges past the frame miss the constants (`E.rodataIn`). -/
theorem disp_view (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {c : Cut2} (hcs : Std c) {t : Fin 3} {Pl : RtState → DataMem → Prop}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) c
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T dtpoff sc a t.val Pl X g d) g st)
    (hX : ∀ σ, X σ g st.data → XN σ0 m0 T sc.lines a t σ g st.data)
    (henv : ∀ w ∈ envW, w ∈ c.words) (hpos : 0 < (g 62).toNat / 4)
    (hend : (g 60).toNat + 24 * ((g 62).toNat / 4) < 2 ^ 64)
    (hdt : ∀ x, InLim (c.envAt k g st.data) c.dirty.tail x → ¬RodataBytes x) :
    ∃ cur : List E, cur.length = (g 62).toNat ∧
      StoresLevel cur ((LeanVM.Prover.treeLayers a.D (a.P t)).getD (g 58).toNat #[]) ∧
      NextOk (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) (off (g 24) 2944) (off (g 24) 1728)
        (g 61) cur (InRange (g 61) (24 * cur.length)) ∧
      NextInv (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) (g 61) cur
        (InRange (g 61) (24 * cur.length)) st.data.dmem ∧
      ∀ p, InRange (g 61) (24 * cur.length) p ∨ InRange (g 60) (24 * (cur.length / 4)) p →
        RtMem σ0 T sc.lines m0.dmem p ∨ InRegions (freedB a) p := by
  obtain ⟨hb, hpb⟩ := hA.p
  obtain ⟨σ, hB, hxn⟩ := hpb.rt
  replace hxn := hX σ hxn
  have hlvD : (g 58).toNat ≤ a.D := by have := hxn.loop.next; have := hxn.loop.le; omega
  obtain ⟨l, ⟨cap, q, -, u8, u16, hle, hes, hblk⟩, hc⟩ := hxn.loop.built.2.2 _ hlvD
  simp only [le_refl, hxn.loop.even, and_self, ↓reduceIte] at hc
  obtain rfl : q = g 61 := BitVec.eq_of_toNat_eq (UsizeAt.unique u8 hxn.cur.1)
  have hlen : l.length = (g 62).toNat := UsizeAt.unique u16 hxn.cur.2.1
  have hla : LiveApart σ st.data.dmem := hB.rt.2.1.1
  have hnb := hxn.next
  simp only [NextBlk] at hnb
  obtain ⟨-, hnew, halg, hap, -⟩ := hnb
  have hcap : (g 62).toNat / 4 ≤ ((g 62).toNat / 4 + (g 84).toNat + 3) / 4 * 4 := by omega
  have hl := hb.loc
  have := (rspOf m0).isLt
  have := hl.2.1
  have hheap : ∀ p, InRange (g 61) (24 * l.length) p → RtMem σ0 T sc.lines m0.dmem p ∨ InRegions (freedB a) p :=
    fun p hp => by
      rcases hblk with h0 | ⟨-, hn | ht⟩
      · unfold InRange at hp; omega
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hp
        exact (hn.2.2 i (by omega)).1.imp_right taken_freed
      · refine .inr (taken_freed ⟨_, ht, ?_⟩)
        unfold InRange at hp ⊢; dsimp only; omega
  have hro : ∀ p, InRange (g 61) (24 * l.length) p → ¬RodataBytes p := fun p hp hr =>
    (hheap p hp).elim (fun h => not_rodata hpre h hr) fun h => rodata_args hpre _ hr (freed_regions h)
  have hsmall : 24 * l.length < 2 ^ 63 := by
    rcases hblk with h0 | ⟨hlq, -⟩
    · omega
    · have := (hla.2.2 _ hlq).2.2.2
      dsimp only at this
      omega
  have hal : (g 60).toNat % 8 = 0 := halg 3 (by decide) (by omega)
  have e1728 := loc_off hl (o := 1728) (by decide)
  have e2336 := loc_off hl (o := 2336) (by decide)
  have e1808 := loc_off hl (o := 1808) (by decide)
  refine ⟨l, hlen, hc, dispView_ok (by unfold NoWrap; omega) hro hal hsmall, ?_, fun p hp => ?_⟩
  rotate_left
  · rcases hp with hp | hp
    · exact hheap p hp
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hp
      exact (hnew.2.2 i (by rw [hlen] at hi; omega)).1.imp_right taken_freed
  have h8 : c.rs[8]? = some (24, 3072) := by
    obtain ⟨t, ht⟩ := hcs.rs
    rw [ht]
    rfl
  have eb : (c.envAt k g st.data).base 8 = g 24 := Env.base_eq (R.regions_some h8)
  have ptr : ∀ (z : Int) (o : Nat), BitVec.ofInt 64 z = BitVec.ofNat 64 o →
      ((Sym.ptr 8 z).eval (c.envAt k g st.data)).toNat = (off (g 24) o).toNat := fun z o h => by
    show ((c.envAt k g st.data).base 8 + BitVec.ofInt 64 z).toNat = _
    rw [eb, h]
  have hfull : (fullS.eval (c.envAt k g st.data)).toNat = l.length / 4 := by
    have h2 : shiftCount .W64 (BitVec.ofNat 64 2) = 2 := by decide
    have ev : (c.envAt k g st.data).vars 62 = g 62 := rfl
    simp only [fullS, nL, Sym.eval, BinOp.apply, low_W64, ext_W64, h2, ev]
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hlen]
  have W := fun {o : Nat} {v : Sym} {x : Nat} (hw : (⟨8, o, 8, v⟩ : Write) ∈ envW)
      (hq : StackLim (8, o, o + 8) = true) (hv : (v.eval (c.envAt k g st.data)).toNat = x) =>
    loc_word hpre hS hcs hA hb (henv _ hw) hq hv
  refine dispView_inv (Stk := scratchRet m0 S) (fun w hw => ?_) (fun x hx hin => ?_) (fun i hi => hnew.1 i (by omega))
    (by rw [hlen]; exact hend) (by unfold NoWrap; omega) (by unfold NoWrap; omega) (E.rodataIn hpre hS hcs hA hdt)
    hes fun p hp hin => ?_
  · simp only [ChunksView.words, dispView, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact W (o := 992) (v := .ptr 8 2336) (by simp [envW]) (by decide) (ptr 2336 2336 (by decide))
    · rw [off_off]; exact W (o := 2344) (v := .ptr 8 1808) (by simp [envW]) (by decide) (ptr 1808 1808 (by decide))
    · exact W (o := 1808) (v := .var 60) (by simp [envW]) (by decide) rfl
    · rw [off_off]; exact W (o := 1816) (v := .lit 512) (by simp [envW]) (by decide) rfl
    · rw [off_off]; exact W (o := 1824) (v := fullS) (by simp [envW]) (by decide) hfull
    · exact W (o := 2336) (v := .ptr 8 2944) (by simp [envW]) (by decide) (ptr 2944 2944 (by decide))
    · exact W (o := 2944) (v := .ptr 8 1728) (by simp [envW]) (by decide) (ptr 1728 1728 (by decide))
    · exact W (o := 1728) (v := .var 61) (by simp [envW]) (by decide) rfl
    · rw [off_off]; exact W (o := 1736) (v := nL) (by simp [envW]) (by decide) (by rw [hlen]; rfl)
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hin
    exact rtMemT_not_stack hpre ((hnew.2.2 i (by omega)).1.imp_right taken_freed) hx
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hin
    rcases hp with hp | hr
    · exact hap i (by omega) (by rw [← hlen]; exact hp)
    · rcases (hnew.2.2 i (by omega)).1 with h | h
      · exact not_rodata hpre h hr
      · exact rodata_args hpre _ hr (freed_regions (taken_freed h))

end

end

end ProverAsm.Bus.X64.Products.BL
