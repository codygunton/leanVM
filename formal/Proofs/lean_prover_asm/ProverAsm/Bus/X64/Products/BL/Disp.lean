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

/-- **The dispatch's view of the current level** at a cut of tree `t` (`XN`) whose words hold the
closure's environment (`envW`), the level's full rows positive: the level `cur` at ghost 61, of
length ghost 62, `build_layers`' stored level; `NextLevelJobSpec`'s hypotheses on the view
(`NextOk`) and the job's invariant (`NextInv`), its inputs the level's scalars. `hend`: `next`'s
block ends below `2^64` (every live block does, user decision 5); `hrod`: the constants in place. -/
theorem disp_view (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {c : Cut2} (hcs : Std c) {t : Fin 3} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) c
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val (XN σ0 m0 T sc.lines a t) g d) g st)
    (henv : ∀ w ∈ envW, w ∈ c.words) (hpos : 0 < (g 62).toNat / 4)
    (hend : (g 60).toNat + 24 * ((g 62).toNat / 4) < 2 ^ 64) (hrod : RodataIn st.data.dmem) :
    ∃ cur : List E, cur.length = (g 62).toNat ∧
      StoresLevel cur ((LeanVM.Prover.treeLayers a.D (a.P t)).getD (g 58).toNat #[]) ∧
      NextOk (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) (off (g 24) 2944) (off (g 24) 1728)
        (g 61) cur (InRange (g 61) (24 * cur.length)) ∧
      NextInv (dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length) (g 61) cur
        (InRange (g 61) (24 * cur.length)) st.data.dmem := by
  obtain ⟨hb, hpb⟩ := hA.p
  obtain ⟨σ, hB, hxn⟩ := hpb.rt
  have hlvD : (g 58).toNat ≤ a.D := by have := hxn.loop.next; have := hxn.loop.le; omega
  obtain ⟨l, ⟨cap, q, -, u8, u16, hle, hes, hblk⟩, hc⟩ := hxn.loop.built.2.2 _ hlvD
  simp only [le_refl, hxn.loop.even, and_self, ↓reduceIte] at hc
  obtain rfl : q = g 61 := BitVec.eq_of_toNat_eq (UsizeAt.unique u8 hxn.cur.1)
  have hlen : l.length = (g 62).toNat := UsizeAt.unique u16 hxn.cur.2.1
  have hla : LiveApart σ st.data.dmem := hB.rt.2.1.1
  have hnb := hxn.next
  simp only [NextBlk] at hnb
  obtain ⟨-, hnew, halg, hap⟩ := hnb
  have hcap : (g 62).toNat / 4 ≤ ((g 62).toNat / 4 + (g 84).toNat + 3) / 4 * 4 := by omega
  have hl := hb.loc
  have := (rspOf m0).isLt
  have := hl.2.1
  have hro : ∀ p, InRange (g 61) (24 * l.length) p → ¬RodataBytes p := fun p hp hr => by
    rcases hblk with h0 | ⟨-, hn | ht⟩
    · unfold InRange at hp; omega
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hp
      rcases (hn.2.2 i (by omega)).1 with h | h
      · exact not_rodata hpre h hr
      · exact hpre.2.2.2.2.2.2.2.2.2.1.2 _ hr (freed_regions (taken_freed h))
    · refine hpre.2.2.2.2.2.2.2.2.2.1.2 _ hr (freed_regions (taken_freed ⟨_, ht, ?_⟩))
      unfold InRange at hp ⊢; dsimp only; omega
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
  refine ⟨l, hlen, hc, dispView_ok (by unfold NoWrap; omega) hro hal hsmall, ?_⟩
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
    (by rw [hlen]; exact hend) (by unfold NoWrap; omega) (by unfold NoWrap; omega) hrod hes fun p hp hin => ?_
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
      · exact hpre.2.2.2.2.2.2.2.2.2.1.2 _ hr (freed_regions (taken_freed h))

end

end

end ProverAsm.Bus.X64.Products.BL
