module

public import ProverAsm.Bus.X64.Balance.Return
public import ProverAsm.Bus.X64.Balance.Share.Walks
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Values
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The steps of the bytecode's share in `leaf::prove_balance`

- `Body.go`, `Body.leafAt`: a walk from a template of `Share/Cuts.lean`, and what the cut keeps at a leaf of it.
- `Ctx`: what each cut of the share keeps of the cuts before it, with the blocks `X` beside. `Ctx.keep`: across a step, `Ctx.walk`: at a leaf that stays in the body.
- `AtEntry.nibbles`: `.LCPI332_6`. `es_word`: a limb of an element of a table. `esOfWords`: an element from its words.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Field.Lanes (tab0 tab1)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

@[expose] public section

/-- The blocks of the call's objects that the share leaves alone, beside the `ProverState`'s. -/
def rest0 (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (s : BusState) : List (BitVec 64 × Nat) :=
  F.blocks c.a ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims

/-- **What each cut of the share keeps of the cuts before it**; the blocks `X` are held beside. -/
structure Ctx [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat)
    (X : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  body : Body c σ' lines (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) 0 m
  sent : Sent c pv sp bytes σ' m
  words0 : Words0 c F m
  wPtr : FW c m 592 F.w.toNat
  cwPtr : FW c m 240 F.cw.toNat
  point : PointOk c z s.point m
  claims : ClaimsAt m.dmem (bf c.m0 248) Cs (busProofOf c.a s).claims
  forms : ∀ l < 3, FormsAt m.dmem (bf c.m0 (1888 + 24 * l)) (Fs l) (sideForms c.a s l)

/-- The ranges `L` are clear of the words of `Ctx`. -/
def ctxClear (L : List (Nat × Nat)) : Bool := words0Clear L && clear L 592 && clear L 240 && clear L 1392 24 && clear L 248 24 && (List.range 3).all fun l ↦ clear L (1888 + 24 * l) 24

/-- The vector register `r` has the lanes `a` and `b`, and zeros above. -/
def X2 (m : MachineData) (r : RegMm) (a b : BitVec 64) : Prop := ∀ j < 8, lane64 (m.zmms.get512 r) j = [a, b].getD j 0

end

public section

section
variable [Kraken.Labels] {env : Env} {m : MachineData} {r : RegMm} {a b : BitVec 64} {x y : Sym}

theorem X2.ok (h : X2 m r a b) (hx : x.eval env = a) (hy : y.eval env = b) : VecOk env [x, y] (m.zmms.get512 r) := fun j hj ↦ by
  have h5 : AvxWidth.W512.bits = 512 := rfl
  rw [h j (by omega)]
  match j with
  | 0 => exact hx.symm
  | 1 => exact hy.symm
  | j + 2 => simp [vlaneAt]

theorem X2.of (h : VecOk env [x, y] (m.zmms.get512 r)) (hx : x.eval env = a) (hy : y.eval env = b) : X2 m r a b := fun j hj ↦ by
  have h5 : AvxWidth.W512.bits = 512 := rfl
  rw [h j (by omega)]
  match j with
  | 0 => exact hx
  | 1 => exact hy
  | j + 2 => simp [vlaneAt]

end

/-! ## Elements and their words -/

theorem limb_lwk (x : E) {m : Nat} (hm : m < 3) : (x.limb ⟨m, hm⟩).lane.toNat = (lwk m x).toNat := by
  match m, hm with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- **A limb of an element of a table.** -/
theorem es_word {d : DataMem} {a : BitVec 64} {xs : Array E} (h : EsAt d a xs.toList) {i : Nat} (hi : i < xs.size) {m : Nat} (hm : m < 3) : WordAt d (a + BitVec.ofNat 64 (24 * i + 8 * m)) 8 (lwk m (xs.getD i 0)).toNat := by
  have h1 := ProverAsm.Bus.X64.LayoutTables.esAt_limb (ProverAsm.Bus.X64.BalanceCallees.FoldHalves.esAt_get h (i := i) (by simpa using hi)) ⟨m, hm⟩
  rw [limb_lwk _ hm, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
  have e : xs.getD i 0 = xs.toList[i]'(by simpa using hi) := by simp [Array.getD, hi]
  rw [e]
  exact wordAt_of_usizeAt h1

/-- **An element from its words.** -/
theorem bytesOfWords {d : DataMem} {a : BitVec 64} {x : E} (hnw : NoWrap a 24) (h : ∀ m < 3, WordAt d (a + BitVec.ofNat 64 (8 * m)) 8 (lwk m x).toNat) : BytesAt d a x.toBytes := by
  have h1 := ProverAsm.Bus.X64.LayoutTables.esAt_of_limbs (x := x) hnw fun j ↦ by
    have := usizeAt_of_wordAt (h j.val j.isLt) (BitVec.isLt _)
    rwa [← limb_lwk x j.isLt] at this
  have := h1.2
  rwa [ProverAsm.Bus.X64.LayoutTables.flatMap_one] at this

section
variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData}

/-- The address of `.LCPI332_6`. -/
abbrev nibAddr : BitVec 64 := (Kraken.label! ".LCPI332_6").toBitVec

/-- **The nibble table** at any cut: a region to read, its words, its alignment; no held block meets it. -/
theorem AtEntry.nibbles (hE : AtEntry c) (h : Body c σ' lines own δ m) :
    Seen c.S c.m0 64 m.dmem (nibAddr, 16) ∧ WordAt m.dmem nibAddr 8 tab0 ∧ WordAt m.dmem (nibAddr + BitVec.ofNat 64 8) 8 tab1 ∧ nibAddr.toNat % 16 = 0 ∧
      ∀ b ∈ own, ∀ q, InRange nibAddr 16 q → ¬ InRange b.1 b.2 q := by
  have hmem : ((".LCPI332_6", reduceNibbles) : Label × List UInt8) ∈ balanceRodata := by simp [balanceRodata]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨htab, -⟩, -⟩ := hE.call.pre
  obtain ⟨⟨hby, hal⟩, hmap, hnw, -⟩ := htab _ hmem
  obtain ⟨R, harg⟩ := hE.roAt (r := (nibAddr, 16)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hmem, rfl⟩))) hmap
  have hin : ∀ q, InRange nibAddr 16 q → InRegions [(nibAddr, 16)] q := fun q hq ↦ ⟨_, List.mem_singleton_self _, hq⟩
  have hnow := fun q hq ↦ R.now hE.home h.call (hin q hq)
  have hget : ∀ i (hi : i < 16), m.dmem.get? (nibAddr + BitVec.ofNat 64 i) = some (reduceNibbles[i]'hi) := fun i hi ↦ by
    rw [(hnow _ (inRange_lt' hi)).1]
    exact hby i hi
  have hw : ∀ o v, o + 8 ≤ 16 → (∀ i (h : i < 8) (h' : o + i < 16), reduceNibbles[o + i]'h' = Sym.byteOf (BitVec.ofNat 64 v) i) → v < 2 ^ 64 → WordAt m.dmem (nibAddr + BitVec.ofNat 64 o) 8 v := fun o v ho hv hlt ↦ by
    have := usizeAt_of_bytes (d := m.dmem) (a := nibAddr + BitVec.ofNat 64 o) (x := BitVec.ofNat 64 v) fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hget (o + i) (by omega), hv i hi (by omega)]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    exact wordAt_of_usizeAt this
  refine ⟨⟨by show 0 < 16; decide, hnw, fun i hi ↦ (hnow _ (inRange_lt' hi)).2.1, fun q hq ↦ (hnow q hq).2.2.2.2.2, harg⟩, ?_, hw 8 tab1 (by decide) (by decide) (by decide), hal, fun b hb q hq hq' ↦ ?_⟩
  · have := hw 0 tab0 (by decide) (by decide) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · obtain ⟨f1, f2, -, -⟩ := R.free q (hin q hq)
    have hm := mapped_in hmap hq
    rcases h.call.own_src hb hq' with (hx | hx | ⟨j, hj, hx⟩) | ⟨r, hr, hx⟩
    · exact f1 hx
    · exact not_none_of_some hm hx
    · exact f2 (inRegions_app.mpr (.inl (line_region hj hx)))
    · exact f2 (inRegions_app.mpr (.inr ⟨r, List.mem_cons_of_mem _ hr, hx⟩))

end

/-- The bound of an aligned address. -/
theorem aligned {x : BitVec 64} (h : x.toNat % 16 = 0) : (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat < 1 := by
  rw [ProverAsm.Bus.X64.LayoutTables.and15_toNat]
  omega

/-- **A slot of the frame at a multiple of 16** is aligned. -/
theorem AtEntry.slotAt [Kraken.Labels] {c : Call} (hE : AtEntry c) (hS : 2464 ≤ c.S) {o : Nat} (ho : o % 16 = 0) (hb : o < 2528) : (BinOp.apply .and .W64 ((frameReg c.m0 2456 64).1 + BitVec.ofInt 64 ((o + 8 : Nat) : Int)) (BitVec.ofNat 64 15)).toNat < 1 := by
  refine aligned ?_
  rw [BitVec.ofInt_natCast, show (frameReg c.m0 2456 64).1 + BitVec.ofNat 64 (o + 8) = bf c.m0 o from frame_slot (F := 2456) o, bf_nat hE (by omega) hb]
  have h1 := hE.home.align
  have h2 := hE.home.rsp.1
  omega

/-! ## Walks -/

section
variable [Host] {k : Nat} {c : Call} {σ' σ'' : RtState} {lines lines'' : Nat → BitVec 64 × Nat} {own wb bs rs X X' : List (BitVec 64 × Nat)} {st st' : MachineState} {A : Cut2} {vs : List (BitVec 64)} {lv : List Leaf} {lf : Leaf}
  {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv pv' : VecHdr} {s : BusState} {sp sp' : Sponge} {bytes bytes' : List UInt8} {δ' : Nat} {m m' : MachineData} {L : List (Nat × Nat)}

set_option quotPrecheck false in
/-- The environment of the template `A` with the ghosts `vs`. -/
local notation "env'" => A.envAt k (ghosts c.m0 2456 vs) st.data

/-- **A walk from a template of this stretch**, its regions the frame and `rs`. -/
theorem Body.go (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (hb : Body c σ' lines own 0 st.data) (hw : run balanceCode Share.jt Share.cuts A.i A.S = some lv) (hrs : A.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: rs)
    (hr : AllOf (Seen c.S c.m0 64 st.data.dmem) rs) (hpw : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : AllOf (fun p ↦ reg st.data p.1 = p.2.eval env') A.regs)
    (hwords : AllOf (fun w ↦ w.n = 8 ∧ WordAt st.data.dmem ((env').base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval env').toNat) A.words)
    (hal : AllOf (fun p ↦ p.1.eval env' = (env').base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases) (hlab : AllOf (fun p ↦ (env').base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hbd : AllOf (fun p ↦ (p.1.eval env').toNat < p.2) A.bounds) (hvr : AllOf (fun p ↦ VecOk env' p.2 (st.data.zmms.get512 p.1)) A.vregs) (hret : AllOf (fun lf ↦ lf.stop.RetOk env' k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env' k st' → Reaches st st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have H := hE.home
  have hfm := frameReg_map H hE.args hb.call (F := 2456) hS
  refine walk_step (s0 := st) hp hw hpc (tmpl_wf H hE.args hS hfm hrs (fun r h ↦ mem_of_allOf hr h) hpw)
    (Cut2.match_of (fun p h ↦ mem_of_allOf hregs h) (fun w hw i hi ↦ ?_) (fun p h ↦ mem_of_allOf hlab h) (fun p h ↦ mem_of_allOf hal h) (fun p h ↦ mem_of_allOf hvr h) fun p h ↦ mem_of_allOf hbd h) hret (.refl _)
    cont
  obtain ⟨h1, h2⟩ := mem_of_allOf hwords hw
  have := known_word h2 (i := i) (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this

/-- **What a cut keeps at a leaf** that writes the frame and held blocks `wb`: the other blocks `bs`, the `ProverState` and the frame outside the leaf's ranges. -/
theorem Body.leafAt (hE : AtEntry c) (hS : 2464 ≤ c.S) (hb : Body c σ' lines own 0 st.data) (hrs : A.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: rs) (hr : AllOf (Seen c.S c.m0 64 st.data.dmem) rs)
    (hpw : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hl : lf.Holds env' k st') {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + δ' = 8) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin lf.S lim = true) (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ 2416) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions (ghosts c.m0 2456 vs))[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRegions wb q))
    (hwo : ∀ b ∈ wb, b ∈ own) (hbs : ∀ b ∈ bs, b ∈ own ∧ b ∉ wb) :
    Body c σ' lines own δ' st'.data ∧ Stay c (frOf lim) bs st.data st'.data ∧ ∀ q, InRange (balancePs c.m0) 288 q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have H := hE.home
  have hk := hb.call
  have hr' : ∀ r ∈ rs, Seen c.S c.m0 64 st.data.dmem r := fun r h ↦ mem_of_allOf hr h
  obtain ⟨h1, h2, h3⟩ := tmpl_leaf (f' := 2456 + δ') H hE.args hk (by decide) hS hrs hr' hpw hl hsp (by omega) hw fun p hp ↦ (hlim p hp).imp (fun h ↦ ⟨h.1, by omega⟩) fun h ↦ ⟨h.1, fun b n hbn ↦ ⟨(h.2 b n hbn).1, fun q hq ↦ by
    obtain ⟨b', hb', hq'⟩ := (h.2 b n hbn).2 q hq
    exact .inr ⟨b', hwo b' hb', hq'⟩⟩⟩
  have key : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRegions wb q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hq' ↦ h3 q hq fun p hp h0 b n hbn hx ↦ by
    obtain ⟨h4, h5⟩ := ((hlim p hp).resolve_left fun h ↦ h0 h.1).2 b n hbn
    have hnw : NoWrap b n := by
      have := List.mem_of_getElem? hbn
      rw [hrs] at this
      rcases List.mem_cons.mp this with h | h
      · rw [Prod.mk.injEq] at h
        rw [h.1, h.2]
        exact frameReg_wrap H hE.args hS
      · exact (hr' _ h).noWrap
    exact hq' (h5 q ((inRange_iff hnw).mpr ⟨by omega, by omega⟩))
  have hps : ∀ q, InRange (balancePs c.m0) 288 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ key q (fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq⟩) fun ⟨b, hb', hq'⟩ ↦ hk.own_ps H (hwo b hb') hq' hq
  refine ⟨⟨h1, holeKept_trans hb.hole fun q _ hn ↦ ?_⟩, ⟨h2, fun b hx q hq ↦ key q (hk.own_stk H (hbs b hx).1 hq) fun ⟨b', hb', hq'⟩ ↦ (hbs b hx).2 (own_eq hk (hbs b hx).1 (hwo b' hb') hq hq' ▸ hb')⟩, hps⟩
  have h6 : ¬ scratchRet c.m0 c.S q := fun hx ↦ not_none_of_some (hk.stk_map H hx) hn
  rw [key q h6 fun ⟨b, hb', hq⟩ ↦ not_none_of_some (mapped_in (own_live hk (hwo b hb')).1 hq) hn]
  exact hn

/-- **`Ctx` over a step** that leaves its blocks and its words. -/
theorem Ctx.keep (hE : AtEntry c) (h : Ctx c F z Fs Cs pv s sp bytes σ' lines X m) (hb : Body c σ'' lines'' (psBlocks c pv' ++ (rest0 c F z Fs Cs s ++ X')) 0 m') (hs : Sent c pv' sp' bytes' σ'' m')
    (hst : Stay c L (rest0 c F z Fs Cs s) m m') (hc : ctxClear L = true) : Ctx c F z Fs Cs pv' s sp' bytes' σ'' lines'' X' m' := by
  simp only [ctxClear, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
  have inR : ∀ {b}, b ∈ F.blocks c.a ∨ b ∈ vb 24 z ∨ b ∈ formBlocks Fs 3 ∨ b ∈ Cs.blocks (busProofOf c.a s).claims → b ∈ rest0 c F z Fs Cs s := fun {b} hx ↦ by
    simp only [rest0, List.mem_append]
    tauto
  exact ⟨hb, hs, h.words0.keep hE h.body hb hst c1 fun b hx ↦ inR (.inl (List.mem_cons_of_mem _ hx)), hst.fw h.wPtr c2 (by omega), hst.fw h.cwPtr c3 (by omega), h.point.keep hst c4 fun b hx ↦ inR (.inr (.inl hx)),
    h.claims.keep (hst.eqs c5 (by omega)) hst.own fun b hx ↦ inR (.inr (.inr (.inr hx))), fun l hl ↦ (h.forms l hl).keep (hst.eqs (c6 l hl) (by omega)) hst.own fun b hx ↦ inR (.inr (.inr (.inl (formBlocks_mem hl b hx))))⟩

/-- The blocks beside are none of the call's. -/
theorem Ctx.sep (h : Ctx c F z Fs Cs pv s sp bytes σ' lines X m) {b : BitVec 64 × Nat} (hX : b ∈ X) : b ∉ psBlocks c pv ∧ b ∉ rest0 c F z Fs Cs s := by
  have hn := own_nodup h.body.call
  rw [List.nodup_append] at hn
  obtain ⟨-, hn, hd⟩ := hn
  rw [List.nodup_append] at hn
  exact ⟨fun h1 ↦ hd b h1 b (List.mem_append_right _ hX) rfl, fun h1 ↦ hn.2.2 b h1 b hX rfl⟩

/-- **`Ctx` at a leaf of a walk**, which writes the frame and the blocks `wb` of `X`; `bs` are blocks of `X` that it does not write. RSP is `δ'` below the body's: for a call the return address is there. -/
theorem Ctx.leaf (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : Ctx c F z Fs Cs pv s sp bytes σ' lines X st.data) (hrs : A.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: rs) (hr : AllOf (Seen c.S c.m0 64 st.data.dmem) rs)
    (hpw : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hl : lf.Holds env' k st') {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + δ' = 8) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin lf.S lim = true) (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ 2416) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions (ghosts c.m0 2456 vs))[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRegions wb q))
    (hwo : ∀ b ∈ wb, b ∈ X) (hbs : ∀ b ∈ bs, b ∈ X ∧ b ∉ wb) :
    Body c σ' lines (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) δ' st'.data ∧ Sent c pv sp bytes σ' st'.data ∧ Stay c (frOf lim) (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ bs)) st.data st'.data := by
  obtain ⟨h1, h2, h3⟩ := h.body.leafAt (bs := psBlocks c pv ++ (rest0 c F z Fs Cs s ++ bs)) hE hS hrs hr hpw hl hsp ho hw hlim (fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ (hwo b hb))) fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · exact ⟨List.mem_append_left _ hb, fun hx ↦ (h.sep (hwo b hx)).1 hb⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact ⟨List.mem_append_right _ (List.mem_append_left _ hb), fun hx ↦ (h.sep (hwo b hx)).2 hb⟩
      · exact ⟨List.mem_append_right _ (List.mem_append_right _ (hbs b hb).1), (hbs b hb).2⟩
  exact ⟨h1, h.sent.keep (fun _ _ h ↦ h) h3 (h2.own.sub fun b hb ↦ List.mem_append_left _ hb), h2⟩

omit [Host] in
theorem Stay.sub (h : Stay c L bs m m') (hs : ∀ b ∈ wb, b ∈ bs) : Stay c L wb m m' := ⟨h.fr, h.own.sub hs⟩

omit [Host] in
theorem Stay.trans {L' : List (Nat × Nat)} {m'' : MachineData} (h : Stay c L bs m m') (h' : Stay c L' bs m' m'') : Stay c (L ++ L') bs m m'' := ⟨h.fr.trans h'.fr, h.own.trans h'.own⟩

/-- **`Ctx` at a leaf that stays in the body.** -/
theorem Ctx.walk (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : Ctx c F z Fs Cs pv s sp bytes σ' lines X st.data) (hrs : A.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: rs) (hr : AllOf (Seen c.S c.m0 64 st.data.dmem) rs)
    (hpw : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hl : lf.Holds env' k st') (hsp : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int))) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin lf.S lim = true) (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ 2416) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions (ghosts c.m0 2456 vs))[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRegions wb q))
    (hwo : ∀ b ∈ wb, b ∈ X) (hbs : ∀ b ∈ bs, b ∈ X ∧ b ∉ wb) (hc : ctxClear (frOf lim) = true) :
    Ctx c F z Fs Cs pv s sp bytes σ' lines X st'.data ∧ Stay c (frOf lim) bs st.data st'.data := by
  obtain ⟨h1, h2, h3⟩ := h.leaf (δ' := 0) hE hS hrs hr hpw hl hsp rfl hw hlim hwo hbs
  exact ⟨h.keep hE h1 h2 (h3.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) hc, h3.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)⟩

omit [Host] in
/-- A word of the frame, as a template asks it. -/
theorem fwin {o v : Nat} {x : BitVec 64} (h : FW c m o v) (hx : x.toNat = v) : WordAt m.dmem ((frameReg c.m0 2456 64).1 + BitVec.ofNat 64 (o + 8)) 8 x.toNat := word_in (F := 2456) h hx

/-- A word of the frame at a leaf. -/
theorem fwout (hrs : A.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: rs) (hl : lf.Holds env' k st') {o v : Nat} {x : Sym} (h : hasWord A lf.S 0 (o + 8) x = true) (hx : (x.eval env').toNat = v) : FW c st'.data o v :=
  hx ▸ tmpl_word hrs hl h

/-- A vector register at a leaf. -/
theorem lanes (hl : lf.Holds env' k st') {r : RegMm} {x y : Sym} {a b : BitVec 64} (h : lf.S.vreg r = some [x, y]) (hx : x.eval env' = a) (hy : y.eval env' = b) : X2 st'.data r a b := .of (hl.1.vregs r _ h) hx hy

end

#guard_axioms Body.go
#guard_axioms Ctx.walk
#guard_axioms AtEntry.nibbles

end

end ProverAsm.Bus.X64.Balance.CutState
