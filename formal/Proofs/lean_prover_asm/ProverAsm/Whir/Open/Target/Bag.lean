module

public import ProverAsm.Whir.Open.Target.Calls
public import ProverAsm.Whir.Open.Target.Span
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The state of the stretch from the powers on

`Bag`: `Hold`; the blocks `kb`, held, with their bytes of the memory `d1`; and the ranges `fs` of the frame with their bytes of `d1`. Each step of the body has a lemma on it:

- `Bag.walk` with `Bag.leaf` (the walk writes the frame only), `Bag.leafB` (also a held block), `Bag.leafF` (the template's regions are pieces of the frame, `fr_region`);
- `Bag.copy`, `Bag.copyB`, `Bag.moveB`, `Bag.fill`, `Bag.free`, `Bag.realloc`, `Bag.span`: the calls.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Contract.Bus.TableInputs (PowersSpec)
open Statement.TranscriptTier (duplexStack DuplexSpec)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **What the stretch is given**: the placed code, the call's entry, and the callees' contracts, each with its stack. The conditions are not shown together: no state that has them all, `OpenImage` among them, is given. -/
structure RingEnv [Host] (rt : Runtime) (S Sr : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (k : Nat) : Prop where
  placed : Placed code k
  pre : OpenPre rt S σ T pool wp tb cell sc a m0
  img : OpenImage S σ T pool wp tb cell sc a m0
  tbs : sc.tbs 0 = tb
  few : a.rest.length + 1 ≤ maxStackedClaims
  size : Sr + (openFrame + 8) ≤ S
  dsize : duplexStack + (openFrame + 8) ≤ S
  cpy : MemcpySpec rt Sr
  mov : MemmoveSpec rt Sr
  fill : MemsetSpec rt Sr
  mal : MallocSpec rt Sr
  rea : ReallocSpec rt Sr
  fre : FreeSpec rt Sr
  dup : DuplexSpec
  pow : PowersSpec rt Sr
  span : ∃ ks, Placed ProverX64V3Clmul.Runtime.EnteredSpanDrop.code ks

/-- The ranges `fs` of the frame avoid `L`. -/
def clearRanges (L fs : List (Nat × Nat)) : Bool := fs.all fun r ↦ clear L r.1 r.2 && Nat.ble (r.1 + r.2) (openFrame + 24)

/-- The words at the offsets `wo` avoid `L`. -/
def clearOffs (L : List (Nat × Nat)) (wo : List Nat) : Bool := wo.all fun o ↦ clear L o && Nat.ble (o + 8) (openFrame + 24)

/-- **Between two steps.** -/
structure Bag [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (d1 : DataMem) (kb : List (BitVec 64 × Nat))
    (fs : List (Nat × Nat)) (f : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (s : Sponge) (ws : List (Nat × Nat)) (m : MachineData) : Prop where
  hold : Hold rt S σ T pool wp tb cell sc a m0 f σ' own s ws m
  sub : ∀ b ∈ kb, b ∈ own
  same : OwnSame kb d1 m.dmem
  ranges : ∀ r ∈ fs, Eqs d1 m.dmem (slot m0 openFrame r.1) r.2

/-- What a leaf that writes the ranges `lim` of the frame is checked for: RSP, the ranges, the words and the ranges to keep. -/
def leafOk (lf : Leaf) (lim : List (Nat × Nat × Nat)) (o f' : Nat) (wo : List Nat) (fs : List (Nat × Nat)) : Bool :=
  decide (lf.S.reg .rsp = some (.ptr 0 (o : Int))) && Nat.beq (o + f') (openFrame + 8) && writesWithin lf.S lim && frameLim openFrame lim && clearOffs (frOf lim) wo && clearRanges (frOf lim) fs

/-- The same where the leaf writes also region 2, of `n` bytes, from `lo` on. -/
def leafOkB (lf : Leaf) (lim : List (Nat × Nat × Nat)) (o f' lo n : Nat) (wo : List Nat) (fs : List (Nat × Nat)) : Bool :=
  decide (lf.S.reg .rsp = some (.ptr 0 (o : Int))) && Nat.beq (o + f') (openFrame + 8) && writesWithin lf.S lim &&
    (lim.all fun p ↦ (p.1 == 0 && Nat.ble (p.2.2 + 40) openFrame) || (p.1 == 2 && Nat.ble lo p.2.1 && Nat.ble p.2.2 n)) && clearOffs (frOf lim) wo && clearRanges (frOf lim) fs

/-- The start of the frame's region, 8 bytes below the body's RSP. -/
def fb (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 (openFrame + 8)

theorem sub_cons {α : Type} {w : α} {l l' : List α} (h : w ∈ l') (ht : ∀ x ∈ l, x ∈ l') : ∀ x ∈ w :: l, x ∈ l' := fun _ hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ h) (ht _)

theorem sub_skip {α : Type} {w : α} {l l' : List α} (ht : ∀ x ∈ l, x ∈ l') : ∀ x ∈ l, x ∈ w :: l' := fun x hx ↦ List.mem_cons_of_mem _ (ht x hx)

theorem sub_nil {α : Type} {l' : List α} : ∀ x ∈ ([] : List α), x ∈ l' := fun _ h ↦ absurd h List.not_mem_nil

/-- The words of a list are all in a longer one, which has them in any order before a common end. -/
macro "sub_words" : tactic => `(tactic| repeat' first
  | exact fun _ h ↦ h
  | exact sub_nil
  | with_reducible exact List.mem_cons_self
  | with_reducible refine sub_cons ?_ ?_
  | with_reducible refine sub_skip ?_
  | with_reducible refine List.mem_cons_of_mem _ ?_)

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {d1 : DataMem}
  {kb own own' : List (BitVec 64 × Nat)} {fs fs' L : List (Nat × Nat)} {f f' : Nat} {s s' : Sponge} {ws ws' : List (Nat × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Hold'" => Hold rt S σ T pool wp tb cell sc a m0
local notation "Bag'" => Bag rt S σ T pool wp tb cell sc a m0 d1 kb

omit [Host] in
theorem clearOffs_all {wo : List Nat} (hw : ws.map (·.1) = wo) (h : clearOffs L wo = true) : clearAll L ws = true := by
  subst hw
  exact h

theorem Bag.next (b : Bag' fs f σ' own s ws m) (h : Hold' f' σ'' own' s' ws' m') (hsub : ∀ x ∈ kb, x ∈ own') (hfr : FrSame m0 openFrame (openFrame + 8 + 16) L m.dmem m'.dmem)
    (ho : OwnSame kb m.dmem m'.dmem) (hs : ∀ r ∈ fs', r ∈ fs) (hc : clearRanges L fs' = true) : Bag' fs' f' σ'' own' s' ws' m' :=
  ⟨h, hsub, b.same.trans ho, fun r hr i hi ↦ by
    have := List.all_eq_true.mp hc r hr
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact (hfr.byte this.1 this.2 hi).trans (b.ranges r (hs r hr) i hi)⟩

theorem Bag.word (b : Bag' fs f σ' own s ws m) {o v : Nat} (hw : OfrWord m0 o v m) : Bag' fs f σ' own s ((o, v) :: ws) m := ⟨b.hold.word hw, b.sub, b.same, b.ranges⟩

theorem Bag.words (b : Bag' fs f σ' own s ws m) (hs : ∀ w ∈ ws', w ∈ ws) : Bag' fs f σ' own s ws' m := ⟨b.hold.sub hs, b.sub, b.same, b.ranges⟩

theorem Bag.range (b : Bag' fs f σ' own s ws m) (hs : ∀ r ∈ fs', r ∈ fs) : Bag' fs' f σ' own s ws m := ⟨b.hold, b.sub, b.same, fun r hr ↦ b.ranges r (hs r hr)⟩

/-- A word by its offset. -/
theorem Bag.get (b : Bag' fs f σ' own s ws m) (o : Nat) {v : Nat} (h : ws.lookup o = some v) : OfrWord m0 o v m := by
  refine b.hold.words (o, v) ?_
  clear b
  induction ws with
  | nil => cases h
  | cons w ws ih =>
    obtain ⟨o', v'⟩ := w
    rw [List.lookup_cons] at h
    by_cases he : o = o'
    · subst he
      simp only [beq_self_eq_true, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
    · rw [show (o == o') = false by simpa using he] at h
      exact List.mem_cons_of_mem _ (ih h)

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {d1 : DataMem} {k : Nat}
  {kb own : List (BitVec 64 × Nat)} {fs fs' : List (Nat × Nat)} {f f' : Nat} {s : Sponge} {ws ws' : List (Nat × Nat)} {s0 st st' : MachineState} {A : Cut2} {l : Label} {vs : List (BitVec 64)}
  {rs : List (BitVec 64 × Nat)} {R : MachineState → Prop} {e : BitVec 64 × Nat} {n N : Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Bag'" => Bag rt S σ T pool wp tb cell sc a m0 d1 kb
local notation "G" => ghosts m0 openFrame (gotAddr l :: vs)
local notation "Env'" => RingEnv rt S Sr σ T pool wp tb cell sc a m0 k

theorem RingEnv.home (E : Env') : Home rt S σ T pool wp tb cell sc taken a.ps m0 := home_of E.pre E.img E.tbs
theorem RingEnv.args (E : Env') : Args σ T pool wp tb cell sc taken a.ps m0 16 := args_of E.pre E.img
theorem RingEnv.argsN (E : Env') (hN : N ≤ 16) : Args σ T pool wp tb cell sc taken a.ps m0 N :=
  ⟨by have := E.args.wrap; omega, fun i hi ↦ E.args.map i (by omega), fun i hi ↦ E.args.still i (by omega), fun i hi ↦ E.args.task i (by omega)⟩
theorem RingEnv.got (E : Env') : ∀ i < 16, GotApart (off (off (rspOf m0) 8) i) 1 := args_got E.img
theorem RingEnv.gotN (E : Env') (hN : N ≤ 16) : ∀ i < N, GotApart (off (off (rspOf m0) 8) i) 1 := fun i hi ↦ args_got E.img i (by omega)
theorem RingEnv.fits (E : Env') : openFrame + 8 ≤ S := Nat.le_trans (Nat.le_add_left _ _) E.size

/-! ## Walks -/

/-- A template with the frame and a GOT slot. -/
theorem GotTmpl.nil {d : DataMem} (hl : l ∈ runtimeSyms) (hr : A.regions G = [frameReg m0 openFrame N, (gotAddr l, 8)]) : GotTmpl N S m0 A l vs [] d :=
  ⟨hl, hr, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil⟩

/-- And one region more. -/
theorem GotTmpl.one {d : DataMem} {r : BitVec 64 × Nat} (hl : l ∈ runtimeSyms) (hr : A.regions G = [frameReg m0 openFrame N, (gotAddr l, 8), r]) (hs : Seen S m0 N d r) (hg : Apart (gotAddr l) 8 r.1 r.2) :
    GotTmpl N S m0 A l vs [r] d :=
  ⟨hl, hr, fun _ h ↦ List.mem_singleton.mp h ▸ hs, List.pairwise_singleton _ _, fun _ h ↦ List.mem_singleton.mp h ▸ hg⟩

/-- The first bytes of a held block. -/
theorem GotTmpl.blk (hN : N ≤ 16) (E : Env') (b : Bag' fs f σ' own s ws st.data) (hl : l ∈ runtimeSyms) (he : e ∈ own) (hn : n ≤ e.2) (h0 : 0 < n)
    (hr : A.regions G = [frameReg m0 openFrame N, (gotAddr l, 8), (e.1, n)]) : GotTmpl N S m0 A l vs [(e.1, n)] st.data.dmem :=
  .one hl hr (own_seen E.home (E.argsN hN) b.hold.kept he hn h0) (got_own_apart b.hold.kept hl he hn h0)

/-- A region of the read-only data, in a walk that does not see the stack arguments. -/
theorem table_seen (E : Env') (b : Bag' fs f σ' own s ws st.data) {r : BitVec 64 × Nat} (hm : r ∈ openReadOnly) (h0 : 0 < r.2) :
    Seen S m0 0 st.data.dmem r ∧ ∀ l ∈ runtimeSyms, Apart (gotAddr l) 8 r.1 r.2 := by
  have Rr := ro_of E.pre E.img
  have hnow := fun q hq ↦ Rr.now E.home b.hold.kept (q := q) ⟨r, hm, hq⟩
  have hw : NoWrap r.1 r.2 := (Rr.off r hm).1.1
  refine ⟨⟨h0, hw, fun i hi ↦ (hnow _ (inRange_lt' hi)).2.1, fun q hq ↦ (hnow q hq).2.2.2.2.2, fun i hi _ ↦ Nat.not_lt_zero i hi⟩, fun l hl ↦
    Fragment.apart_of_disjoint (by decide) h0 ((got_at b.hold.kept).1 l hl).2.1 hw fun q hq hq' ↦ (Rr.off r hm).2 l hl (q - gotAddr l).toNat hq ?_⟩
  have e : gotAddr l + BitVec.ofNat 64 (q - gotAddr l).toNat = q := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]
  exact hq'

/-- **A word of the frame**, for a template. -/
theorem fw_ok (hT : GotTmpl N S m0 A l vs rs st.data.dmem) (b : Bag' fs f σ' own s ws st.data) {o v : Nat} {x : Sym} (h : ws.lookup o = some v) (hx : (x.eval (A.envAt k G st.data)).toNat = v) :
    (fw o x).n = 8 ∧ WordAt st.data.dmem ((A.envAt k G st.data).base (fw o x).r + BitVec.ofNat 64 (fw o x).off) 8 ((fw o x).v.eval (A.envAt k G st.data)).toNat := by
  refine ⟨rfl, ?_⟩
  have h0 : (A.envAt k G st.data).base 0 = (frameReg m0 openFrame N).1 := by
    show (((A.regions G)[0]?).map (·.1)).getD 0 = _
    rw [hT.regions]; rfl
  show WordAt _ ((A.envAt k G st.data).base 0 + BitVec.ofNat 64 (o + 8)) 8 (x.eval (A.envAt k G st.data)).toNat
  rw [h0, hx]
  exact fr_word (b.get o h)

/-- **A walk.** -/
theorem Bag.walk (E : Env') (hN : N ≤ 16) (b : Bag' fs openFrame σ' own s ws st.data) (hT : GotTmpl N S m0 A l vs rs st.data.dmem) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv) (hpc : st.pc = Host.addrOf (k + A.i)) {regs : List (Reg64 × Sym)} {words : List Write}
    (hAr' : A.regs = (.rsp, .ptr 0 8) :: regs) (hAw : A.words = ⟨1, 0, 8, .label l⟩ :: words) (hregs : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (A.envAt k G st.data)) regs)
    (hwords : AllOf (fun w ↦ w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k G st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k G st.data)).toNat) words)
    (hlab : AllOf (fun p ↦ (A.envAt k G st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels) (hal : A.aliases = [])
    (hv : AllOf (fun p ↦ VecOk (A.envAt k G st.data) p.2 (st.data.zmms.get512 p.1)) A.vregs) (hb : AllOf (fun p ↦ (p.1.eval (A.envAt k G st.data)).toNat < p.2) A.bounds)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k G st.data) k) lv) (hr : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k G st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  got_walk E.home (E.argsN hN) (E.gotN hN) E.fits hT b.hold.kept E.placed hw hpc hAr' (fun _ h ↦ mem_of_allOf hregs h) hAw (fun _ h ↦ mem_of_allOf hwords h) (fun _ h ↦ mem_of_allOf hlab h) hal (fun _ h ↦ mem_of_allOf hv h)
    (fun _ h ↦ mem_of_allOf hb h) hret hr cont

/-- **A leaf that writes only the frame.** -/
theorem Bag.leaf (E : Env') (hN : N ≤ 16) (b : Bag' fs openFrame σ' own s ws st.data) (hT : GotTmpl N S m0 A l vs rs st.data.dmem) {lf : Leaf} (hl : lf.Holds (A.envAt k G st.data) k st') (lim : List (Nat × Nat × Nat))
    {o : Nat} {wo : List Nat} (hs : ∀ w ∈ ws', w ∈ ws) (hf : ∀ r ∈ fs', r ∈ fs) (hwo : ws'.map (·.1) = wo) (hok : leafOk lf lim o f' wo fs' = true) :
    Bag' fs' f' σ' own s ws' st'.data ∧ FrSame m0 openFrame (openFrame + 8 + 16) (frOf lim) st.data.dmem st'.data.dmem ∧ OwnSame own st.data.dmem st'.data.dmem := by
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
  obtain ⟨g1, g2, g3⟩ := b.hold.leaf E.home (E.argsN hN) (E.gotN hN) E.fits E.args hT hl h1 (Nat.eq_of_beq_eq_true h2) h3 h4 hs (clearOffs_all hwo h5)
  exact ⟨b.next g1 b.sub g2 (fun c hc ↦ g3 c (b.sub c hc)) hf h6, g2, g3⟩

/-- **A leaf that writes also the held block `e`**, region 2. -/
theorem Bag.leafB (E : Env') (b : Bag' fs openFrame σ' own s ws st.data) (hT : GotTmpl 16 S m0 A l vs ((e.1, n) :: rs) st.data.dmem) (he : e ∈ own) (hn : n ≤ e.2) (hkt : ∀ b ∈ taken, b ∈ kb) (hek : e ∉ kb)
    {lf : Leaf} (hl : lf.Holds (A.envAt k G st.data) k st') (lim : List (Nat × Nat × Nat)) (lo : Nat) {o : Nat} {wo : List Nat} (hs : ∀ w ∈ ws', w ∈ ws) (hf : ∀ r ∈ fs', r ∈ fs)
    (hwo : ws'.map (·.1) = wo) (hok : leafOkB lf lim o f' lo n wo fs' = true) :
    Bag' fs' f' σ' own s ws' st'.data ∧ FrSame m0 openFrame (openFrame + 8 + 16) (frOf lim) st.data.dmem st'.data.dmem ∧
      (∀ i < lo, i < n → st'.data.dmem.get? (e.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (e.1 + BitVec.ofNat 64 i)) := by
  have H := E.home
  simp only [leafOkB, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
  have h4' := List.all_eq_true.mp h4
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h4'
  have hreg : (A.regions G)[2]? = some (e.1, n) := by rw [hT.regions]; rfl
  obtain ⟨g1, g2⟩ := hT.all H E.args E.got E.fits b.hold.kept
  have hkb := own_live b.hold.kept he
  obtain ⟨k1, k2, k3⟩ := tmpl_leaf H E.args b.hold.kept (by decide) E.fits hT.regions g1 g2 hl h1 (Nat.eq_of_beq_eq_true h2) h3 fun p hp ↦ (h4' p hp).imp id fun h ↦ ⟨by rw [h.1.1]; decide, fun c m hc ↦ by
    rw [h.1.1, hreg, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨h.2, fun q hq ↦ .inr ⟨e, he, Nat.lt_of_lt_of_le hq hn⟩⟩⟩
  have key : ∀ q, ¬ scratchRet m0 S q → ¬ (e.1.toNat + lo ≤ q.toNat ∧ q.toNat < e.1.toNat + n) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hx ↦ k3 q hq fun p hp h0 c m hc hr ↦ by
    have h := (h4' p hp).resolve_left fun h ↦ h0 h.1
    rw [h.1.1, hreg, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have h7 := h.1.2
    have h8 := h.2
    exact hx ⟨by omega, by omega⟩
  have inE : ∀ q, e.1.toNat + lo ≤ q.toNat ∧ q.toNat < e.1.toNat + n → InRange e.1 e.2 q := fun q hq ↦ (inRange_iff hkb.2.1).mpr ⟨by omega, by omega⟩
  have hos : OwnSame kb st.data.dmem st'.data.dmem := fun c hc q hq ↦ key q (b.hold.kept.own_stk H (b.sub c hc) hq) fun hx ↦ hek (own_eq b.hold.kept (b.sub c hc) he hq (inE q hx) ▸ hc)
  have h9 := b.hold.step k1 b.hold.taken k2 (fun c hc ↦ hos c (hkt c hc)) (fun q hq ↦ key q (fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq⟩) fun hx ↦ b.hold.kept.own_ps H he (inE q hx) hq) hs (clearOffs_all hwo h5)
  refine ⟨b.next h9 b.sub k2 hos hf h6, k2, fun i hi hn' ↦ ?_⟩
  have hin : InRange e.1 e.2 (e.1 + BitVec.ofNat 64 i) := inRange_lt' (by omega)
  refine key _ (b.hold.kept.own_stk H he hin) fun hx ↦ ?_
  rw [toNat_add_ofNat _ _ (by omega)] at hx
  omega

/-- A word of a region at a leaf. -/
theorem region_word {lf : Leaf} (hl : lf.Holds (A.envAt k G st.data) k st') {r o' : Nat} {b : BitVec 64} {N : Nat} (hr : (A.regions G)[r]? = some (b, N)) (v : Sym) {x : BitVec 64}
    (h : hasWord A lf.S r o' v = true) (hx : v.eval (A.envAt k G st.data) = x) : WordAt st'.data.dmem (b + BitVec.ofNat 64 o') 8 x.toNat := hx ▸ leaf_word hl.1 h hr

/-! ## Pieces of the frame as regions -/

theorem fb_nat (E : Env') : (fb m0).toNat = (rspOf m0).toNat - (openFrame + 8) := E.home.sub E.fits

theorem fb_add (E : Env') {o : Nat} (ho : o ≤ openFrame + 16) : (fb m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - (openFrame + 8) + o := by
  have h1 := E.home.rsp
  have h2 := E.args.wrap
  have h3 := E.fits
  rw [toNat_add_ofNat _ _ (by rw [fb_nat E]; omega), fb_nat E]

omit [Host] in
theorem fb_slot (m0 : MachineData) (o : Nat) : fb m0 + BitVec.ofNat 64 (o + 8) = slot m0 openFrame o := frame_slot (n := 16) o

theorem fr_region (E : Env') (h : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' sc.lines own st.data) {o n : Nat} (ho : o + n ≤ openFrame + 16) :
    Mapped st.data.dmem (fb m0 + BitVec.ofNat 64 o) n ∧ NoWrap (fb m0 + BitVec.ofNat 64 o) n := by
  have h1 := E.home.rsp
  have h2 := E.args.wrap
  have h3 := E.fits
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [fb_add E (by omega)]; omega⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frameReg_map E.home E.args h E.fits (o + i) (by show o + i < openFrame + 16 + 16; omega)

theorem fr_apart (E : Env') {o n o' n' : Nat} (ho : o + n ≤ openFrame + 16) (ho' : o' + n' ≤ openFrame + 16) (h : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (fb m0 + BitVec.ofNat 64 o) n (fb m0 + BitVec.ofNat 64 o') n' := by
  unfold Apart
  rw [fb_add E (by omega), fb_add E (by omega)]
  omega

theorem fr_seen (E : Env') {o n : Nat} (ho : o + n ≤ openFrame + 16) {d : DataMem} {r : BitVec 64 × Nat} (hr : Seen S m0 0 d r) : Apart (fb m0 + BitVec.ofNat 64 o) n r.1 r.2 := by
  have h := frameReg_apart E.home (E.argsN (Nat.zero_le 16)) E.fits hr
  have h1 : (frameReg m0 openFrame 0).1.toNat = (fb m0).toNat := rfl
  have h2 : (frameReg m0 openFrame 0).2 = openFrame + 16 := rfl
  unfold Apart at h ⊢
  rw [h1, h2, fb_nat E] at h
  rw [fb_add E (by omega)]
  omega

/-- **A leaf of a template on pieces of the frame**, which writes only in the code offsets from `lo` to `hi`. -/
theorem Bag.leafF (E : Env') {g : Nat → BitVec 64} (b : Bag' fs openFrame σ' own s ws st.data) (hP : Places st.data.dmem (A.regions g)) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st')
    (h0 : (A.regions g)[0]? = some (fb m0, n)) (hsp : lf.S.reg .rsp = some (.ptr 0 8)) (lim : List (Nat × Nat × Nat)) (lo hi : Nat) (hhi : hi + 48 ≤ openFrame) (hw : writesWithin lf.S lim = true)
    (hlim : ∀ p ∈ lim, ∀ r n, (A.regions g)[p.1]? = some (r, n) → ∃ o, o ≤ openFrame + 16 ∧ r = fb m0 + BitVec.ofNat 64 o ∧ lo + 8 ≤ o + p.2.1 ∧ o + p.2.2 ≤ hi + 8)
    (hs : ∀ w ∈ ws', w ∈ ws) (hf : ∀ r ∈ fs', r ∈ fs) {wo : List Nat} (hwo : ws'.map (·.1) = wo) (hok : (clearOffs [(lo, hi)] wo && clearRanges [(lo, hi)] fs') = true) :
    Bag' fs' openFrame σ' own s ws' st'.data ∧ SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) := by
  have H := E.home
  have h1 := H.rsp
  have h3 := E.fits
  have h2 := E.args.wrap
  have hF : openFrame = 18056 := rfl
  have key : ∀ q, InLim (A.envAt k g st.data) lim q → (rspOf m0).toNat - openFrame + lo ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - openFrame + hi := fun q ⟨p, hp, c, m, hc, g1, g2⟩ ↦ by
    obtain ⟨o, h4, rfl, h5, h6⟩ := hlim p hp c m hc
    rw [fb_add E h4] at g1 g2
    omega
  have stk : ∀ q, InLim (A.envAt k g st.data) lim q → scratchRet m0 S q := fun q hq ↦ H.stkR.mpr (by have := key q hq; omega)
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 openFrame := by
    have h4 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 := hl.1.regs .rsp _ hsp
    have h5 : (A.envAt k g st.data).base 0 = fb m0 := by show (((A.regions g)[0]?).map (·.1)).getD 0 = _; rw [h0]; rfl
    rw [h4, h5]
    exact (body_rsp openFrame).symm
  obtain ⟨g1, g2⟩ := any_leaf H b.hold.kept (by omega) hP hl hrsp hw fun q hq ↦ .inl ⟨H.stk.mpr (by have := key q hq; omega), fun hx ↦ by have := key q hq; have := (H.pushes (by omega)).mp hx; omega⟩
  have hfr : FrSame m0 openFrame (openFrame + 8 + 16) [(lo, hi)] st.data.dmem st'.data.dmem := fun i hi' hr ↦ g2 _ fun hx ↦ by
    have h4 := key _ hx
    rw [H.slot_nat (F := openFrame) h2 (by omega) hi'] at h4
    have := hr _ List.mem_cons_self
    simp only at this
    omega
  have hos : ∀ c ∈ own, ∀ q, InRange c.1 c.2 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun c hc q hq ↦ g2 q fun hx ↦ b.hold.kept.own_stk H hc hq (stk q hx)
  rw [Bool.and_eq_true] at hok
  exact ⟨b.next (b.hold.step g1 b.hold.taken hfr (fun c hc ↦ hos c (b.hold.taken c hc)) (fun q hq ↦ g2 q fun hx ↦ H.stk_blocks (stk q hx) ⟨_, List.mem_cons_self, hq⟩) hs (clearOffs_all hwo hok.1)) b.sub hfr
    (fun c hc ↦ hos c (b.sub c hc)) hf hok.2, g2⟩

/-- **A vector register in another template**, of two lanes. -/
theorem vec_two {env env' : Env} {x y x' y' : Sym} {z : BitVec 512} (h : VecOk env [x, y] z) (h0 : x'.eval env' = x.eval env) (h1 : y'.eval env' = y.eval env) : VecOk env' [x', y'] z := fun j hj ↦ by
  refine (h j hj).trans ?_
  match j with
  | 0 => exact h0.symm
  | 1 => exact h1.symm
  | _ + 2 => rfl

/-! ## Calls -/

/-- **`memcpy` into the frame.** -/
theorem Bag.copy (E : Env') (b : Bag' fs (openFrame + 8) σ' own s ws st.data) {o : Nat} {D : BitVec 64} (ho : o + n + 48 ≤ openFrame) (h0 : 0 < n) (hpc : st.pc = Kraken.label! "memcpy")
    (hdi : reg st.data .rdi = slot m0 openFrame o) (hdx : (reg st.data .rdx).toNat = n) (hsi : reg st.data .rsi = D) (hA : Mapped st.data.dmem D n ∧ NoWrap D n) (hap : Apart (slot m0 openFrame o) n D n)
    (hs : ∀ w ∈ ws', w ∈ ws) (hf : ∀ r ∈ fs', r ∈ fs) {wo : List Nat} (hwo : ws'.map (·.1) = wo) (hok : (clearOffs [(o, o + n)] wo && clearRanges [(o, o + n)] fs') = true) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Bag' fs' openFrame σ' own s ws' st'.data → FrSame m0 openFrame (openFrame + 8 + 16) [(o, o + n)] st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ i < n, st'.data.dmem.get? (slot m0 openFrame o + BitVec.ofNat 64 i) = st.data.dmem.get? (D + BitVec.ofNat 64 i)) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  rw [Bool.and_eq_true] at hok
  exact b.hold.copy E.home E.args E.cpy E.size ho h0 hpc hdi hdx hsi hA.1 hA.2 hap hs (clearOffs_all hwo hok.1) hr fun st' hpc' h hfr hos hsv hcp hr' ↦
    cont st' hpc' (b.next h b.sub hfr (fun c hc ↦ hos c (b.sub c hc)) hf hok.2) hfr hos hsv hcp hr'

/-- **After a callee that writes the first `n` bytes of the block `e`.** -/
theorem Bag.outB (E : Env') (b : Bag' fs (openFrame + 8) σ' own s ws st.data) (he : e ∈ own) (hn : n ≤ e.2) (hkt : ∀ b ∈ taken, b ∈ kb) (hek : e ∉ kb) {m' : MachineData}
    (hk : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ' sc.lines own m') (hs : SameOutside st.data.dmem m'.dmem fun q ↦ InRange e.1 n q ∨ scratch st.data Sr q)
    {wo : List Nat} (hwo : ws.map (·.1) = wo) (hok : (clearOffs [] wo && clearRanges [] fs) = true) :
    Bag' fs openFrame σ' own s ws m' ∧ FrSame m0 openFrame (openFrame + 8 + 16) [] st.data.dmem m'.dmem := by
  have H := E.home
  have hF : openFrame = 18056 := rfl
  have up : ∀ q, InRange e.1 n q → InRange e.1 e.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hn
  have hfr := fr_out (L := []) H b.hold.kept E.size hs E.args fun j hj hq ↦ by
    have hst := (slot_cases H E.args (F := openFrame) (Nat.le_trans (Nat.le_add_right _ 8) E.fits) hj).1
    exact ((b.hold.kept.own_src he (up _ hq)).elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩).elim
  have hos : OwnSame kb st.data.dmem m'.dmem := own_out H b.hold.kept E.size hs b.sub fun c hc q hq hw ↦ hek (own_eq b.hold.kept (b.sub c hc) he hq (up q hw) ▸ hc)
  rw [Bool.and_eq_true] at hok
  exact ⟨b.next (b.hold.step hk b.hold.taken hfr (fun c hc ↦ hos c (hkt c hc)) (ps_out H b.hold.kept E.size hs fun q hq hw ↦ b.hold.kept.own_ps H he (up q hw) hq) (fun _ h ↦ h) (clearOffs_all hwo hok.1)) b.sub hfr hos
    (fun _ h ↦ h) hok.2, hfr⟩

/-- The start of a held block, for a callee. -/
theorem Bag.lent (E : Env') (b : Bag' fs (openFrame + 8) σ' own s ws st.data) (he : e ∈ own) (hn : n ≤ e.2) : NoWrap e.1 n ∧ ∀ q, InRange e.1 n q → Mine S a.ps own m0 q ∧ ¬ scratchRet st.data Sr q := by
  have h := block_lent E.home b.hold.kept (Sr := Sr) (by decide) E.size he (o := 0) (k := n) (by omega) _ List.mem_cons_self
  simpa [off] using h

/-- **`memcpy` into the held block `e`.** -/
theorem Bag.copyB (E : Env') (b : Bag' fs (openFrame + 8) σ' own s ws st.data) (he : e ∈ own) (hn : n ≤ e.2) (h0 : 0 < n) (hkt : ∀ b ∈ taken, b ∈ kb) (hek : e ∉ kb) {D : BitVec 64}
    (hpc : st.pc = Kraken.label! "memcpy") (hdi : reg st.data .rdi = e.1) (hdx : (reg st.data .rdx).toNat = n) (hsi : reg st.data .rsi = D) (hA : Mapped st.data.dmem D n ∧ NoWrap D n) (hap : Apart e.1 n D n)
    {wo : List Nat} (hwo : ws.map (·.1) = wo) (hok : (clearOffs [] wo && clearRanges [] fs) = true) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Bag' fs openFrame σ' own s ws st'.data → FrSame m0 openFrame (openFrame + 8 + 16) [] st.data.dmem st'.data.dmem →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ i < n, st'.data.dmem.get? (e.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (D + BitVec.ofNat 64 i)) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hL := b.lent E he hn
  refine copy_step E.home b.hold.kept (by decide) (by decide) E.size hdi hdx h0 hL.1 hL.2 hr E.cpy hpc hsi hA.1 hA.2 hap fun st' hpc' hk hsv hcp hs hr' ↦ ?_
  obtain ⟨h1, h2⟩ := b.outB E he hn hkt hek hk hs hwo hok
  exact cont st' hpc' h1 h2 hsv hcp hr'

/-- **`memmove` into the held block `e`.** -/
theorem Bag.moveB (E : Env') (b : Bag' fs (openFrame + 8) σ' own s ws st.data) (he : e ∈ own) (hn : n ≤ e.2) (h0 : 0 < n) (hkt : ∀ b ∈ taken, b ∈ kb) (hek : e ∉ kb) {D : BitVec 64}
    (hpc : st.pc = Kraken.label! "memmove") (hdi : reg st.data .rdi = e.1) (hdx : (reg st.data .rdx).toNat = n) (hsi : reg st.data .rsi = D) (hA : Mapped st.data.dmem D n ∧ NoWrap D n)
    {wo : List Nat} (hwo : ws.map (·.1) = wo) (hok : (clearOffs [] wo && clearRanges [] fs) = true) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Bag' fs openFrame σ' own s ws st'.data → FrSame m0 openFrame (openFrame + 8 + 16) [] st.data.dmem st'.data.dmem →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ i < n, st'.data.dmem.get? (e.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (D + BitVec.ofNat 64 i)) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hL := b.lent E he hn
  refine move_step E.home b.hold.kept (by decide) (by decide) E.size hdi hdx h0 hL.1 hL.2 hr E.mov hpc hsi hA.1 hA.2 fun st' hpc' hk hsv hcp hs hr' ↦ ?_
  obtain ⟨h1, h2⟩ := b.outB E he hn hkt hek hk hs hwo hok
  exact cont st' hpc' h1 h2 hsv hcp hr'

/-- **`memset` of a place of the frame.** -/
theorem Bag.fill (E : Env') (b : Bag' fs (openFrame + 8) σ' own s ws st.data) {o : Nat} (ho : o + n + 48 ≤ openFrame) (h0 : 0 < n) (hpc : st.pc = Kraken.label! "memset")
    (hdi : reg st.data .rdi = slot m0 openFrame o) (hdx : (reg st.data .rdx).toNat = n) (hsi : reg st.data .rsi = 0)
    (hs : ∀ w ∈ ws', w ∈ ws) (hf : ∀ r ∈ fs', r ∈ fs) {wo : List Nat} (hwo : ws'.map (·.1) = wo) (hok : (clearOffs [(o, o + n)] wo && clearRanges [(o, o + n)] fs') = true) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Bag' fs' openFrame σ' own s ws' st'.data → OwnSame own st.data.dmem st'.data.dmem →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  rw [Bool.and_eq_true] at hok
  have hL := (slot_lent E.home b.hold.kept (by decide) E.size ho).1 _ List.mem_cons_self
  refine fill_step E.home b.hold.kept (by decide) (by decide) E.size hdi hdx h0 hL.1 hL.2 hr E.fill hpc hsi fun st' hpc' hk hsv _ hq hr' ↦ ?_
  obtain ⟨h1, h2, h3⟩ := b.hold.out E.home E.args E.size ho hk hq hs (clearOffs_all hwo hok.1)
  exact cont st' hpc' (b.next h1 b.sub h2 (fun c hc ↦ h3 c (b.sub c hc)) hf hok.2) h3 hsv hr'

/-- **`free` of the held block `e`.** -/
theorem Bag.free (E : Env') (b : Bag' fs (openFrame + 8) σ' own s ws st.data) (he : e ∈ own) (hkt : ∀ b ∈ taken, b ∈ kb) (hek : e ∉ kb) (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = e.1)
    {wo : List Nat} (hwo : ws.map (·.1) = wo) (hok : (clearOffs [] wo && clearRanges [] fs) = true) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = retOf st.data → Bag' fs openFrame σ'' (own.filter (· ≠ e)) s ws st'.data → OwnSame (own.filter (· ≠ e)) st.data.dmem st'.data.dmem →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  rw [Bool.and_eq_true] at hok
  have hin : ∀ c ∈ kb, c ∈ own.filter (· ≠ e) := fun c hc ↦ List.mem_filter.mpr ⟨b.sub c hc, decide_eq_true fun h ↦ hek (h ▸ hc)⟩
  have key : Eventually (step1 Host.exe) (fun st' ↦ ∃ σ'', st'.pc = retOf st.data ∧ Bag' fs openFrame σ'' (own.filter (· ≠ e)) s ws st'.data ∧ OwnSame (own.filter (· ≠ e)) st.data.dmem st'.data.dmem ∧
      ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) st :=
    free_step E.home E.args E.fre E.size (by decide) (by decide) b.hold.kept he hpc hdi fun st' σ'' hpc' hk hsv hfr hos hps ↦ .done _ ⟨σ'', hpc', b.next (b.hold.step hk (fun c hc ↦ hin c (hkt c hc)) hfr
      (fun c hc ↦ hos c (hin c (hkt c hc))) hps (fun _ h ↦ h) (clearOffs_all hwo hok.1)) hin hfr (fun c hc ↦ hos c (hin c hc)) (fun _ h ↦ h) hok.2, hos, hsv⟩
  exact (eventually_reaches key).bind fun st' ⟨⟨σ'', h1, h2, h3, h4⟩, hr'⟩ ↦ cont st' σ'' h1 h2 h3 h4 (hr.trans hr')

/-- **The drop of a span of no subscriber**, in the frame at `o`. -/
theorem Bag.span (E : Env') (b : Bag' fs (openFrame + 8) σ' own s ws st.data) {o : Nat} (ho : o + 8 + 48 ≤ openFrame) (hpc : st.pc = Kraken.label! spanLabel) (hdi : reg st.data .rdi = slot m0 openFrame o)
    (hw : OfrWord m0 o 2 st.data) {wo : List Nat} (hwo : ws.map (·.1) = wo) (hok : (clearOffs [] wo && clearRanges [] fs) = true) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Bag' fs openFrame σ' own s ws st'.data → OwnSame own st.data.dmem st'.data.dmem →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨ks, hks⟩ := E.span
  have H := E.home
  have hF : openFrame = 18056 := rfl
  have h40 : spanStack + (openFrame + 8) ≤ S := Nat.le_trans (by decide : spanStack + (openFrame + 8) ≤ duplexStack + (openFrame + 8)) E.dsize
  have hrt := b.hold.kept.rtPre H (Sr := spanStack) (by omega) h40
  have hL := (slot_lent H b.hold.kept (Sr := spanStack) (by decide) h40 (o := o) (k := 8) ho).1 _ List.mem_cons_self
  have hrun := span_spec hks st.data ⟨hrt.1, by rw [hdi]; exact hw, by rw [hdi]; exact hL.1, by
    rw [hdi]
    have h1 := hrt.1.1
    have h2 := hrt.1.2.1
    refine Fragment.apart_of_disjoint (by decide) (by decide) hL.1 ?_ fun q hq hx ↦ (hL.2 q hq).2 hx
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    omega⟩
  rw [← hpc] at hrun
  refine (eventually_reaches hrun).bind fun st' ⟨⟨hpc', hsp, hso, hk, hsv, hdf⟩, hr'⟩ ↦ ?_
  have hs : SameOutside st.data.dmem st'.data.dmem fun q ↦ False ∨ scratch st.data spanStack q := fun q hq ↦ hso q fun hx ↦ hq (.inr hx)
  have hk' := out_kept H b.hold.kept h40 hs (by omega) hk hsp (hdf.trans b.hold.kept.df) fun _ h ↦ h.elim
  have hfr := fr_out (L := []) H b.hold.kept h40 hs E.args fun _ _ h ↦ h.elim
  have hos : OwnSame own st.data.dmem st'.data.dmem := own_out H b.hold.kept h40 hs (fun _ h ↦ h) fun _ _ _ _ h ↦ h
  rw [Bool.and_eq_true] at hok
  exact cont st' hpc' (b.next (b.hold.step hk' b.hold.taken hfr (fun c hc ↦ hos c (b.hold.taken c hc)) (ps_out H b.hold.kept h40 hs fun _ _ h ↦ h) (fun _ h ↦ h) (clearOffs_all hwo hok.1)) b.sub hfr
    (fun c hc ↦ hos c (b.sub c hc)) (fun _ h ↦ h) hok.2) hos hsv (hr.trans hr')

/-- **`realloc` of the held block `e` to its first `n` bytes.** It returns `0`, or a new block with these bytes. -/
theorem Bag.realloc (E : Env') (b : Bag' fs (openFrame + 8) σ' own s ws st.data) (he : e ∈ own) (hn : n ≤ e.2) (h0 : 0 < n) (hkt : ∀ b ∈ taken, b ∈ kb) (hek : e ∉ kb)
    (hpc : st.pc = Kraken.label! "realloc") (hdi : reg st.data .rdi = e.1) (hsi : (reg st.data .rsi).toNat = n)
    {wo : List Nat} (hwo : ws.map (·.1) = wo) (hok : (clearOffs [] wo && clearRanges [] fs) = true) (hr : Reaches s0 st)
    (cont : ∀ st' σ'' own', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → Bag' fs openFrame σ'' own' s ws st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches st st' → Reaches s0 st' →
      (reg st'.data .rax ≠ 0 → (reg st'.data .rax, n) ∈ own' ∧ (reg st'.data .rax, n) ∉ kb ∧ ∀ i < n, st'.data.dmem.get? (reg st'.data .rax + BitVec.ofNat 64 i) = st.data.dmem.get? (e.1 + BitVec.ofNat 64 i)) → (reg st'.data .rax = 0 → Host.refuses) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := E.home
  have hk := b.hold.kept
  have hF : openFrame = 18056 := rfl
  have hrt := hk.rtPre H (Sr := Sr) (by omega) E.size
  obtain ⟨hm, hw, hne, -, hpos, -⟩ := own_live hk he
  have hrun := E.rea σ' e.2 st.data ⟨hrt, by rw [hdi]; exact hk.own.live e he, by rw [hdi]; exact hm, by rw [hdi]; exact hw,
    fun i hi hx ↦ hk.own_stk H he (inRange_lt' hi) (stk_ret H (hk.callee_ret H (by omega) E.size (by rw [hdi] at hx; exact hx))), by rw [hsi]; exact h0, hk.rule H (by decide) E.fits⟩
  rw [← hpc] at hrun
  rw [Bool.and_eq_true] at hok
  refine (eventually_reaches hrun).bind fun st' ⟨⟨hpc', hsp, ⟨σ'', hx, _⟩, hdf⟩, hr'⟩ ↦ ?_
  simp only [hdi, hsi] at hx
  have e1 : (fun q ↦ False ∨ InRegions [] q) = fun _ : BitVec 64 ↦ False := by funext q; simp [InRegions]
  have e2 : (InRegions [] : BitVec 64 → Prop) = fun _ ↦ False := by funext q; simp [InRegions]
  have e3 : (fun q ↦ False ∨ InRegions [e] q) = InRange e.1 e.2 := by funext q; simp [InRegions]
  have e4 : (InRegions [e] : BitVec 64 → Prop) = InRange e.1 e.2 := by funext q; simp [InRegions]
  rcases hx with ⟨hz, hp, hl, why⟩ | ⟨hz, hp, hh, -, hby, hl⟩
  · have hp' : RtPostRel rt Sr σ' σ'' (fun q ↦ False ∨ InRegions [] q) (InRegions []) st.data st'.data := by rw [e1, e2]; exact hp
    have hno : ∀ b ∈ ([] : List (BitVec 64 × Nat)), b ∈ own := fun _ h ↦ absurd h List.not_mem_nil
    have hk' := swap_kept H hk (by omega) E.size hp' hno hsp hdf (fun c ↦ by rw [hl]; simp) (.inl rfl) (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ h.elim) fun _ h ↦ h.elim
    have ee : swapped own [] [] = own := by simp [swapped]
    rw [ee] at hk'
    have hfr := swap_frame (L := []) H hk (by omega) E.size hp' hno E.args fun _ _ h ↦ h.elim
    have hos : OwnSame own st.data.dmem st'.data.dmem := swap_own H hk (by omega) E.size hp' hno (fun c hc ↦ ⟨hc, List.not_mem_nil⟩) fun _ _ _ _ h ↦ h
    exact cont st' σ'' own hpc' hsp (b.next (b.hold.step hk' b.hold.taken hfr (fun c hc ↦ hos c (b.hold.taken c hc)) (swap_ps H hk (by omega) E.size hp' hno fun _ _ h ↦ h) (fun _ h ↦ h) (clearOffs_all hwo hok.1)) b.sub hfr
      (fun c hc ↦ hos c (b.sub c hc)) (fun _ h ↦ h) hok.2) hp.1.1 hr' (hr.trans hr') (fun h ↦ absurd hz h) fun _ ↦ why
  · obtain ⟨p, hpe⟩ : ∃ p, reg st'.data .rax = p := ⟨_, rfl⟩
    rw [hpe] at hz hh hby hl
    have hp' : RtPostRel rt Sr σ' σ'' (fun q ↦ False ∨ InRegions [e] q) (InRegions [e]) st.data st'.data := by rw [e3, e4]; exact hp
    have hold : ∀ c ∈ [e], c ∈ own := fun c hc ↦ List.mem_singleton.mp hc ▸ he
    have hmv : TranscriptTier.Moved Sr σ' σ'' st.data st'.data [e] [(p, n)] := .inr fun c hc ↦ by
      have e5 : (TranscriptTier.InRegions [e] : BitVec 64 → Prop) = InRange e.1 e.2 := by funext q; simp [TranscriptTier.InRegions]
      rw [List.mem_singleton.mp hc, e5]
      exact hh
    have hps : ∀ c ∈ [(p, n)], 0 < c.2 := fun c hc ↦ by rw [List.mem_singleton.mp hc]; exact h0
    have hk' := swap_kept H hk (by omega) E.size hp' hold hsp hdf (fun c ↦ by
      rw [hl, List.mem_cons, ProverAsm.Transcript.X64Tier.mem_erase_iff_of_apart hk.la.2.1 hpos]
      simp [or_comm]) hmv (Nat.le_refl 1) hps (fun _ h ↦ h.elim) fun _ h ↦ h.elim
    have hin : ∀ c ∈ kb, c ∈ own ∧ c ∉ [e] := fun c hc ↦ ⟨b.sub c hc, fun h ↦ hek (List.mem_singleton.mp h ▸ hc)⟩
    have hsw : ∀ c ∈ kb, c ∈ swapped own [e] [(p, n)] := fun c hc ↦ mem_swapped.mpr (.inr (hin c hc))
    have hfr := swap_frame (L := []) H hk (by omega) E.size hp' hold E.args fun _ _ h ↦ h.elim
    have hos : OwnSame kb st.data.dmem st'.data.dmem := swap_own H hk (by omega) E.size hp' hold hin fun _ _ _ _ h ↦ h
    have hkp : (p, n) ∉ kb := fun hx ↦ (swap_new hk hold hmv hps List.mem_cons_self).elim (fun h ↦ h (b.sub _ hx)) fun h ↦ hek (List.mem_singleton.mp h ▸ hx)
    have hcp : ∀ i < n, st'.data.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (e.1 + BitVec.ofNat 64 i) := by
      rw [Nat.min_eq_right hn] at hby
      exact fun i hi ↦ copied (fun i hi ↦ hm i (by omega)) hby hi
    exact cont st' σ'' _ hpc' hsp (b.next (b.hold.step hk' (fun c hc ↦ hsw c (hkt c hc)) hfr (fun c hc ↦ hos c (hkt c hc)) (swap_ps H hk (by omega) E.size hp' hold fun _ _ h ↦ h) (fun _ h ↦ h) (clearOffs_all hwo hok.1)) hsw hfr
      hos (fun _ h ↦ h) hok.2) hp.1.1 hr' (hr.trans hr') (fun _ ↦ by rw [hpe]; exact ⟨mem_swapped.mpr (.inl List.mem_cons_self), fun hx ↦ hkp hx, fun i hi ↦ hcp i hi⟩) fun h ↦ absurd (hpe.symm.trans h) hz

end

#guard_axioms Bag.leafF
#guard_axioms Bag.realloc
#guard_axioms Bag.span

end

end ProverAsm.Whir.Open.Target
