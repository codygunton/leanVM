module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundState
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Goes
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# Places of `prove_layer`'s body whose memory is a fact of some blocks (x86-64)

- `Dep c bl fr F`: the fact `F` of the memory depends only on the blocks `bl` and the ranges `fr` of the frame;
- `St c x fr F d`: the run, the saved registers and `F`; a leaf that writes the frame off `fr` keeps it (`St.leaf`), so does a callee (`St.after`);
- `gotW f A`: the template `A` with the GOT slot of `f`, which each place has (`TAt.got`);
- `stepMalloc`, `stepCalloc`, `stepFree`: a call of the library from a place to the next.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (InRegions Region VecHdr psSize)
open ProverAsm.Contract.Prove.Cut (Saved)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Row (rbpSlots)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks inRange_of_lt eq_add_of_inRange)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open Round (gC_nil)

set_option Elab.async false

@[expose] public section

/-- **The fact `F` depends only on the blocks `bl` and the frame's ranges `fr`.** -/
def Dep (c : LCall) (bl : List Region) (fr : List (Nat × Nat)) (F : DataMem → Prop) : Prop :=
  ∀ d d' : DataMem, (∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q) →
    (∀ ab ∈ fr, ∀ j, ab.1 ≤ j → j < ab.2 → d'.get? (c.l + BitVec.ofNat 64 j) = d.get? (c.l + BitVec.ofNat 64 j)) → F d → F d'

/-- The ranges `dr` have none of the bytes of `fr`, which are in the frame. -/
def offFr (dr fr : List (Nat × Nat)) : Bool := fr.all fun ab ↦ decide (ab.2 ≤ 74480) && dr.all fun cd ↦ decide (ab.2 ≤ cd.1) || decide (cd.2 ≤ ab.1)

/-- A leaf's ranges: in the frame, off `fr`. -/
def offLim (lim : List (Nat × Nat × Nat)) (fr : List (Nat × Nat)) : Bool :=
  lim.all (fun q ↦ decide (q.1 = 0) && decide (q.2.2 ≤ 74480)) && offFr (lim.map fun q ↦ (q.2.1, q.2.2)) fr

/-- **What the run has at a place.** -/
structure St [Host] (c : LCall) (x : Rx) (fr : List (Nat × Nat)) (F : DataMem → Prop) (d : MachineData) : Prop where
  run : x.Run c d
  df : d.df = false
  saved : Saved (rbpSlots c.m0) c.m0 d.dmem
  dep : Dep c x.bl fr F
  fact : F d.dmem

/-- The name of a function's GOT slot, as the code has it. -/
def gotL (f : Label) : Label := match f with
  | "malloc" => "malloc@GOTPCREL"
  | "calloc" => "calloc@GOTPCREL"
  | "free" => "free@GOTPCREL"
  | "memset" => "memset@GOTPCREL"
  | _ => "memcpy@GOTPCREL"

/-- The template `A` with the GOT slot of `f` as region `1`. -/
def gotR (f : Label) (A : Cut2) : Cut2 := { A with rs := [(17, 74480), (19, 8)], ro := [1], aliases := [(.label (gotL f), 1, 0)] }

def gotW (f : Label) (A : Cut2) : Cut2 := { gotR f A with words := [⟨1, 0, 8, .label f⟩] ++ (gotR f A).words }

/-- The library's functions that the code calls through its GOT. -/
def libs : List Label := ["malloc", "calloc", "free", "memset", "memcpy"]

/-- The check of `TAt.got`. -/
def gotOk (f : Label) (A : Cut2) : Bool :=
  edgeT [(19, .label (gotL f))] A (gotR f A) 1 A.S [] (gotR f A).aliases [] && decide (A.S.reg .rsp = some (.ptr 0 (.ofNat 16)))

/-- **A place.** -/
abbrev Pl [Host] (k : Nat) (c : LCall) (A : Cut2) (x : Rx) (fr : List (Nat × Nat)) (F : DataMem → Prop) (Q : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  TAt k c A (fun g d ↦ St c x fr F d ∧ Q g) g st

end

public section

section
variable {c : LCall} {bl bl' : List Region} {fr : List (Nat × Nat)} {F F' : DataMem → Prop}

theorem Dep.mono (h : Dep c bl fr F) (hs : ∀ b ∈ bl, b ∈ bl') : Dep c bl' fr F := fun d d' h1 h2 ↦ h d d' (fun b hb ↦ h1 b (hs b hb)) h2

theorem Dep.and (h : Dep c bl fr F) (h' : Dep c bl fr F') : Dep c bl fr fun d ↦ F d ∧ F' d := fun d d' h1 h2 hF ↦ ⟨h d d' h1 h2 hF.1, h' d d' h1 h2 hF.2⟩

theorem Dep.triv : Dep c bl fr fun _ ↦ True := fun _ _ _ _ _ ↦ trivial

theorem Dep.frMono {fr' : List (Nat × Nat)} (h : Dep c bl fr F) (hs : ∀ b ∈ fr, b ∈ fr') : Dep c bl fr' F := fun d d' h1 h2 ↦ h d d' h1 fun b hb ↦ h2 b (hs b hb)

/-- Elements in a block. -/
theorem Dep.elems {p : BitVec 64} {n sz : Nat} {f : Nat → LeanVM.Parameters.E} (hb : (p, sz) ∈ bl) (hn : 24 * n ≤ sz) : Dep c bl fr fun d ↦ ElemsAt d p n f :=
  fun _ _ h1 _ h ↦ ElemsAt.congr h fun _ hi ↦ h1 _ hb _ (inRange_of_lt _ (show _ < sz by omega))

/-- Elements in the frame. -/
theorem Dep.elemsF {o o' n : Nat} {f : Nat → LeanVM.Parameters.E} (hb : (o, o') ∈ fr) (hn : o + 24 * n ≤ o') : Dep c bl fr fun d ↦ ElemsAt d (c.l + BitVec.ofNat 64 o) n f :=
  fun _ _ _ h2 h ↦ ElemsAt.congr h fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h2 _ hb _ (show o ≤ o + i by omega) (show o + i < o' by omega)

end

section
variable [Host] {k : Nat} {c : LCall} {x x' : Rx} {fr : List (Nat × Nat)} {F : DataMem → Prop} {Q : (Nat → BitVec 64) → Prop} {A B : Cut2} {g : Nat → BitVec 64} {s0 st st1 st2 : MachineState}
  {P : (Nat → BitVec 64) → MachineData → Prop} {S1 : SState} {σ2 : RtState} {d d' : MachineData}

omit [Host] in
theorem offFr_spec {dr : List (Nat × Nat)} (h : offFr dr fr = true) {ab : Nat × Nat} (hab : ab ∈ fr) : ab.2 ≤ 74480 ∧ ∀ cd ∈ dr, ab.2 ≤ cd.1 ∨ cd.2 ≤ ab.1 := by
  have := List.all_eq_true.mp h ab hab
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] using this

/-- **A step that changes the frame off `fr`.** -/
theorem St.frame (he : LEntry c) (h : St c x fr F d) (hk : Kept d.dmem d'.dmem) (hs : SameOutside d.dmem d'.dmem (InRange c.l 74480)) (hdf : d'.df = false)
    (hf : ∀ ab ∈ fr, ∀ j, ab.1 ≤ j → j < ab.2 → d'.dmem.get? (c.l + BitVec.ofNat 64 j) = d.dmem.get? (c.l + BitVec.ofNat 64 j)) : St c x fr F d' :=
  ⟨h.run.write he hk hs fun _ hq ↦ .inl (he.stk_scratch (he.frameOk.1.frame_stk hq)), hdf, h.run.saved he h.saved (D := fun _ ↦ False) (hs.mono fun _ h ↦ .inl h) fun _ h ↦ h.elim, h.dep,
    h.dep _ _ (fun _ hb _ hq ↦ h.run.same_frame he hs hb hq) hf h.fact⟩

/-- **The state after a leaf that writes the frame off `fr`.** -/
theorem St.leaf (he : LEntry c) (hA : TAt k c A P g st) (h : St c x fr F st.data) (hm : Match (A.envAt k g st.data) S1 st1.data) {lim : List (Nat × Nat × Nat)} (h0 : fr0 A = true)
    (hl : offLim lim fr = true) (hw : writesWithin S1 lim = true) : St c x fr F st1.data ∧ SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) lim) := by
  unfold offLim at hl
  obtain ⟨hl1, hl2⟩ := Bool.and_eq_true_iff.mp hl
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 74480 := fun q hq ↦ by simpa using List.all_eq_true.mp hl1 q hq
  have hS := hm.sameOutside_within hA.wf hw
  have hF : SameOutside st.data.dmem st1.data.dmem (InRange c.l 74480) := hS.mono fun q ⟨w, hw, b, sz, hb, q1, q2⟩ ↦ by
    have hb : (A.regions g)[w.1]? = some (b, sz) := hb
    rw [(hl' w hw).1, reg0 hA.fixed h0] at hb
    cases hb
    have := (hl' w hw).2
    unfold InRange
    bv_omega
  refine ⟨h.frame he (hm.kept_ro hA.wf) hF (hm.df.trans h.df) fun ab hab j h1 h2 ↦ hS _ fun ⟨w, hw, b, sz, hb, q1, q2⟩ ↦ ?_, hS⟩
  have hb : (A.regions g)[w.1]? = some (b, sz) := hb
  rw [(hl' w hw).1, reg0 hA.fixed h0] at hb
  cases hb
  obtain ⟨h3, h4⟩ := offFr_spec hl2 hab
  have h5 := h4 _ (List.mem_map_of_mem hw)
  have hj : j < 74480 := by omega
  have e := he.frameOk.1.base_add (o := j) hj
  have e' : c.dc.base = c.l := rfl
  rw [e'] at e
  rw [e] at q1 q2
  dsimp only at h5
  omega

/-- **The state after a callee** that took `G` and wrote `D` and the frame's ranges `dr`: the blocks `bl0` are off both. -/
theorem St.after (he : LEntry c) (h : St c x fr F d) (hR : x'.Run c d') {G D : BitVec 64 → Prop} {dr : List (Nat × Nat)} (L : LSt c.dc 16 (KeepBut c x.σ d.dmem G D) dr d σ2 d') {bl0 : List Region}
    (h0 : ∀ b ∈ bl0, b ∈ x.bl ∧ b ∈ x'.bl ∧ ∀ q, InRange b.1 b.2 q → ¬G q ∧ ¬D q) (hd : Dep c bl0 fr F) (hsc : ∀ q, G q ∨ D q → ¬scratchRet c.m0 c.N q) (ho : offFr dr fr = true) : St c x' fr F d' :=
  ⟨hR, L.df, saved_keep he h.run h.saved L hsc, hd.mono fun b hb ↦ (h0 b hb).2.1,
    hd _ _ (fun b hb q hq ↦ (L.keep q ⟨h.run.keepB he (h0 b hb).1 hq, (h0 b hb).2.2 q hq⟩).1) (fun ab hab j h1 h2 ↦ L.frame j (by have := (offFr_spec ho hab).1; omega) fun cd hcd hin ↦ by
      have := (offFr_spec ho hab).2 cd hcd
      omega) h.fact⟩

/-- **The next place** after a leaf that writes the frame off `fr`. -/
theorem Pl.next {Q' : (Nat → BitVec 64) → Prop} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (he : LEntry c) (hA : Pl k c A x fr F Q g st) (hm : Match (A.envAt k g st.data) S1 st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) (hl : offLim lim fr = true) (hok : edgeT σ A B B.rs.length S1 lim [] [] = true) (hQ : Q' (gOf σ (A.envAt k g st.data))) :
    Pl k c B x fr F Q' (gOf σ (A.envAt k g st.data)) st1 := by
  have h := hok
  unfold edgeT edgeOkF at h
  simp only [Bool.and_eq_true] at h
  exact hA.edge he hm hpc hok (fresh2_none (Nat.le_refl _)) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    ⟨(hA.p.1.leaf he hA hm h.1.1.1.1 hl h.1.1.2.1.1.2).1, hQ⟩

/-- **The test of an allocation's answer** in the ghost `r`: the refused one ends the process, and the code goes on with the other. -/
theorem stepTest {Q' : (Nat → BitVec 64) → Prop} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {cts : List Nat} {Sn : SState} {r i : Nat} {l f : Label}
    (hp : Placed code k) (he : LEntry c) (hA : Pl k c A x fr F Q g st)
    (hw : run code jumpTargets cts A.i A.S = some [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var r) (.var r)) (.lit 0), true)], Sn, .call rawVecHandleErrorLabel A.ret⟩,
      ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var r) (.var r)) (.lit 0), false)], S1, .at B.i⟩])
    (hi : (i, some l) ∈ callsIn Row.layerCode 0 Row.layerCode.length) (hf : ProverAsm.Contract.Prove.Cut.allocOf.lookup l = some (f, (· = 0))) (hAi : A.i = i + 1)
    (hrdi : Sn.reg .rdi = some (.lit 8)) (hl : offLim lim fr = true) (hok : edgeT σ A B B.rs.length S1 lim [] [] = true)
    (hans : (g r = 0 ∧ NullFrom s0 f st ∧ Host.refuses) ∨ g r ≠ 0) (hQ : g r ≠ 0 → Q' (gOf σ (A.envAt k g st.data))) :
    Goes k s0 (fun st' ↦ Pl k c B x fr F Q' (gOf σ (A.envAt k g st.data)) st') st := fun hr0 ↦ by
  have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.var r) (.var r)) (.lit 0)).eval (A.envAt k g st.data) = decide (g r = 0) := by
    rw [ProverAsm.Bus.X64.Sort.ev_eq]
    show decide (BinOp.apply .and .W64 (g r) (g r) = _) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rfl
  refine ProverAsm.Runtime.At2.walkReach hp hA hw ⟨rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, hcs, hpc⟩ hre ↦ ?_, fun st1 ⟨hm, hcs, hpc⟩ hre ↦ ?_, trivial⟩
  · obtain ⟨-, hn, why⟩ := hans.resolve_right fun h ↦ h (of_decide_eq_true (hc.symm.trans hcs.1))
    refine .done _ ⟨hr0.trans hre, .inr (refused_lib hi hf hn (by rw [hA.pc, hAi]) hre (.inl ⟨hpc.1, ?_, why⟩))⟩
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    exact (by decide : (8#64 : BitVec 64) ≠ 0)
  · exact .done _ ⟨hr0.trans hre, .inl (hA.next he hm hpc hl hok (hQ (of_decide_eq_false (hc.symm.trans hcs.1))))⟩

/-! ## The GOT slot -/

theorem gotL_ok : ∀ f ∈ libs, f ∈ runtimeSyms ∧ gotAddr f = (Kraken.Labels.label! (gotL f)).toBitVec := by
  intro f hf
  simp only [libs, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩

/-- **Each place knows the GOT slot of `f`.** -/
theorem TAt.got {f : Label} (hf : f ∈ libs) (he : LEntry c) (hA : TAt k c A P g st) (hR : x.Run c st.data) (hdf : st.data.df = false) (h : gotOk f A = true) :
    ∃ g1, TAt k c (gotW f A) (fun _ _ ↦ True) g1 st ∧ g1 19 = gotAddr f ∧ ∀ j, j ≠ 19 → g1 j = g j := by
  unfold gotOk at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hA0 : fr0 A = true := by
    unfold edgeT at h1
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1.1.1
  have hB0 : fr0 (gotR f A) = true := by
    unfold edgeT at h1
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1.1.2
  have hrsp : rspOf st.data = c.l + BitVec.ofNat 64 16 := Round.TAt.ptr0 hA hA0 hA.m (of_decide_eq_true h2)
  obtain ⟨hgot, hgw⟩ := (hR.lst he hrsp hdf).regGot (gotL_ok f hf).1
  let E0 := A.envAt k g st.data
  have e19 : gOf [(19, .label (gotL f))] E0 19 = gotAddr f := (gotL_ok f hf).2.symm
  have vl : ∀ j, j ≠ 19 → gOf [(19, .label (gotL f))] E0 j = g j := fun j h ↦ gOf_ne fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact h
  have hf1 : Fixed (blank c) 74472 (gOf [(19, .label (gotL f))] E0) := hA.fixed.of_low fun j hj ↦ vl j (by omega)
  have hr1 : RegsAt c st.data (gotR f A) (gOf [(19, .label (gotL f))] E0) := RegsAt.ro (rs := [(19, 8)]) rfl rfl fun e he' ↦ by
    rw [List.mem_singleton] at he'
    subst he'
    show Reg1 c.dc st.data (gOf [(19, .label (gotL f))] E0 19, 8)
    rw [e19]
    exact hgot
  have hA1 : TAt k c (gotR f A) (fun g' _ ↦ g' = gOf [(19, .label (gotL f))] E0) (gOf [(19, .label (gotL f))] E0) st :=
    hA.edge (B := gotR f A) he hA.m hA.pc h1 (hr1.fresh he hf1 hB0) (fun q hq ↦ by
      have hq : q ∈ [_] := hq
      rw [List.mem_singleton] at hq
      subst hq
      exact (BitVec.add_zero _).symm) (fun q hq ↦ absurd hq List.not_mem_nil) rfl
  generalize gOf [(19, .label (gotL f))] E0 = g1 at hA1 e19 vl
  have b1 : ((gotR f A).regions g1)[1]? = some (gotAddr f, 8) := by
    rw [Cut.regions_get]; show some (g1 19, 8) = _; rw [e19]
  refine ⟨g1, (TAt.know (A := gotR f A) hA1 (ws := [⟨1, 0, 8, .label f⟩]) fun w hw i hi ↦ ?_).facts trivial, e19, vl⟩
  rw [List.mem_singleton] at hw
  subst hw
  rw [show ((gotR f A).envAt k g1 st.data).base 1 = gotAddr f from Env.base_eq b1]
  show st.data.dmem.get? (gotAddr f + BitVec.ofNat 64 (0 + i)) = _
  rw [Nat.zero_add]
  exact known_of hgw hi

/-- **The return of a callee** to the template `B`, which has the frame alone. -/
theorem TAt.backG {f : Label} (hf : f ∈ libs) (he : LEntry c) (hA : TAt k c (gotW f A) P g st) (h19 : g 19 = gotAddr f) (hm : Match ((gotW f A).envAt k g st.data) S1 st1.data)
    (hR : x.Run c st1.data) (hdf : st1.data.df = false) (hrsp : rspOf st1.data = c.l + 8#64) {G D : BitVec 64 → Prop} {dr : List (Nat × Nat)}
    (hL : LSt c.dc 16 (KeepBut c x.σ st1.data.dmem G D) dr st1.data σ2 st2.data) (hGD : ∀ q, G q ∨ D q → InRegions x.bl q ∨ InRange c.l 74480 q)
    (hsv : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) (hpc : st2.pc = Host.addrOf (k + B.i)) {res : List (Reg64 × Nat)} {lim : List (Nat × Nat × Nat)}
    (hok : backT [] res (gotW f A) B S1 lim dr = true) {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gC [] res [] ((gotW f A).envAt k g st.data) st2.data) st2.data) :
    TAt k c B P' (gC [] res [] ((gotW f A).envAt k g st.data) st2.data) st2 := by
  refine hA.back he hm hL (dx := []) (fun r b n hr hb i hi ↦ ?_) hsv hpc (by rw [hL.rsp, hrsp, BitVec.add_assoc]; rfl) hok hP
  match r, hr with
  | 1, _ =>
    rw [Cut.regions_get] at hb
    have hb : some (g 19, 8) = some (b, n) := hb
    rw [h19] at hb
    cases hb
    have hf := (gotL_ok f hf).1
    have hg := hR.got_off he hf hi
    have hL1 := hR.lst he (r := 8) hrsp hdf
    have key : ¬(G (gotAddr f + BitVec.ofNat 64 i) ∨ D (gotAddr f + BitVec.ofNat 64 i)) := fun h ↦ by
      rcases hGD _ h with ⟨b', hb', hq⟩ | h
      · exact hg.2.2.2 _ (hR.blocks _ hb').1 hq
      · exact hg.1 (frame_ret he h)
    exact .inl ⟨⟨(hL1.regGot hf).1.2.1 i hi, (hL1.rt.2.2.1 f hf).2.2 i hi, fun hs ↦ hg.1 (he.stk_ret hs)⟩, fun h ↦ key (.inl h), fun h ↦ key (.inr h)⟩
  | r + 2, _ =>
    rw [Cut.regions_get, show (gotW f A).rs[r + 2]? = none from List.getElem?_eq_none (Nat.le_add_left 2 r)] at hb
    cases hb

/-- The ghosts that a call leaves: all but the results'. -/
theorem gC_res {res : List (Reg64 × Nat)} {j : Nat} (h : ∀ p ∈ res, j ≠ p.2) : gC [] res [] (A.envAt k g d) d' j = g j := by
  unfold gC
  rw [show (res.find? fun q ↦ q.2 == j) = none from List.find?_eq_none.mpr fun q hq ↦ by simpa using Ne.symm (h q hq)]
  rfl

/-! ## The library's calls -/

/-- The check of a library call from `A` to `B`: the GOT slot, the leaf's state, the return. -/
@[expose] def libOk (f : Label) (A B : Cut2) (S1 : SState) (lim : List (Nat × Nat × Nat)) (dr : List (Nat × Nat)) (res : List (Reg64 × Nat)) (fr : List (Nat × Nat)) : Bool :=
  gotOk f A && offLim lim fr && writesWithin S1 lim && decide (S1.reg .rsp = some (.ptr 0 8)) && backT [] res (gotW f A) B S1 lim dr && offFr dr fr && fr0 (gotW f A) && (decide (f ∈ libs))

/-- **To the entry of a library function.** -/
theorem Pl.enter {f : Label} {lim : List (Nat × Nat × Nat)} {dr : List (Nat × Nat)} {res : List (Reg64 × Nat)} {cts : List Nat} (hp : Placed code k) (he : LEntry c) (hA : Pl k c A x fr F Q g st)
    (hok : libOk f A B S1 lim dr res fr = true) (hw : run code jumpTargets cts (gotW f A).i (gotW f A).S = some [⟨[], S1, .call f B.i⟩]) (hrt : A.ret = B.i) :
    Goes k s0 (fun st1 ↦ ∃ g1, TAt k c (gotW f A) (fun _ _ ↦ True) g1 st ∧ g1 19 = gotAddr f ∧ (∀ j, j ≠ 19 → g1 j = g j) ∧ Match ((gotW f A).envAt k g1 st.data) S1 st1.data ∧
      st1.pc = Kraken.label! f ∧ retOf st1.data = Host.addrOf (k + B.i) ∧ St c x fr F st1.data ∧ rspOf st1.data = c.l + 8#64) st := by
  unfold libOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hok
  obtain ⟨g1, hA1, h19, hl⟩ := hA.got h8 he hA.p.1.run hA.p.1.df h1
  refine Goes.of (hA1.walk hp hw ⟨show (Host.addrOf (k + A.ret)).toBitVec = _ by rw [hrt], trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩)
  exact ⟨g1, hA1, h19, hl, hm, hpc.1, hpc.2, (hA.p.1.leaf he hA1 hm h7 h2 h3).1, hA1.rsp8 h7 hm h4⟩

/-- **A call of `malloc`** for `n` bytes, the answer in the ghost `r`. -/
theorem stepMalloc {S n r : Nat} {lim : List (Nat × Nat × Nat)} {cts : List Nat} (hp : Placed code k) (he : LEntry c) (hmal : MallocSpec c.rt S) (hSi : Fits c S) (hA : Pl k c A x fr F Q g st)
    (hok : libOk "malloc" A B S1 lim [(0, 16)] [(.rax, r)] fr = true) (hw : run code jumpTargets cts (gotW "malloc" A).i (gotW "malloc" A).S = some [⟨[], S1, .call "malloc" B.i⟩]) (hrt : A.ret = B.i)
    (hdi : S1.reg .rdi = some (.lit n)) (hn : 0 < n ∧ n < 2 ^ 64) (hQ : ∀ g', (∀ j, j ≠ 19 → j ≠ r → g' j = g j) → Q g') :
    Goes k s0 (fun st2 ↦ ∃ x' g2, Pl k c B x' fr F Q g2 st2 ∧ (x'.sp = x.sp ∧ x'.pf = x.pf ∧ x'.lines = x.lines) ∧ (∀ j, j ≠ 19 → j ≠ r → g2 j = g j) ∧
      ((g2 r = 0 ∧ (NullFrom s0 "malloc" st2 ∧ Host.refuses) ∧ x'.bl = x.bl) ∨ (g2 r ≠ 0 ∧ x'.bl = (g2 r, n) :: x.bl))) st := by
  refine (Pl.enter hp he hA hok hw hrt).bind fun st1 ⟨g1, hA1, h19, hl, hm, hpc, hret, hS, hrsp⟩ ↦ ?_
  unfold libOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  refine Goes.cpsR (P := fun st2 ↦ ∃ σ2, st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ LSt c.dc 16 (Keep c x.σ st1.data.dmem) [(0, 16)] st1.data σ2 st2.data ∧
      ((reg st2.data .rax = 0 ∧ LRun c x.lines x.bl x.sp x.pf x.pv σ2 st2.data ∧ Host.refuses) ∨ Got c x.lines x.bl x.sp x.pf x.pv x.σ st1.data.dmem (reg st2.data .rax) n σ2 st2.data))
    (fun R cont ↦ hS.run.malloc hmal hSi he hrsp hS.df hpc (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hdi]; exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hn.2)) hn.1
      fun st2 σ2 a1 a2 a3 a4 ↦ cont st2 ⟨σ2, a1, a2, a3, a4⟩) ?_
  rintro st2 ⟨σ2, hpc2, hsv, hL, hans⟩ hre hr0
  have hL' : LSt c.dc 16 (KeepBut c x.σ st1.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16)] st1.data σ2 st2.data := hL.sub fun _ h ↦ h.1
  have hgr : gC [] [(.rax, r)] [] ((gotW "malloc" A).envAt k g1 st.data) st2.data r = reg st2.data .rax := by
    unfold gC
    rw [show ([(Reg64.rax, r)].find? fun q ↦ q.2 == r) = some (.rax, r) by simp]
  have hgl : ∀ j, j ≠ 19 → j ≠ r → gC [] [(.rax, r)] [] ((gotW "malloc" A).envAt k g1 st.data) st2.data j = g j := fun j h h' ↦
    (gC_res fun p hp ↦ by rw [List.mem_singleton.mp hp]; exact h').trans (hl j h)
  have fin : ∀ x' : Rx, x'.Run c st2.data → (∀ b ∈ x.bl, b ∈ x'.bl) → Pl k c B x' fr F Q (gC [] [(.rax, r)] [] ((gotW "malloc" A).envAt k g1 st.data) st2.data) st2 := fun x' hR' hb ↦
    TAt.backG hok.2 he hA1 h19 hm hS.run hS.df hrsp hL' (fun _ h ↦ (h.elim id id).elim) hsv (hpc2.trans hret) hok.1.1.1.2
      ⟨hS.after he hR' hL' (fun b hb' ↦ ⟨hb', hb b hb', fun _ _ ↦ ⟨id, id⟩⟩) hS.dep (fun _ h ↦ (h.elim id id).elim) hok.1.1.2, hQ _ hgl⟩
  rcases hans with ⟨h0, hR', why⟩ | ⟨h0, hR', -⟩
  · exact .done ⟨{ x with σ := σ2 }, _, fin _ hR' fun _ h ↦ h, ⟨rfl, rfl, rfl⟩, hgl, .inl ⟨hgr.trans h0, ⟨⟨st1, ⟨hr0, hpc, hpc2.symm⟩, hre, by rw [hL.rsp, hrsp, BitVec.add_assoc]; rfl, h0⟩, why⟩, rfl⟩⟩
  · exact .done ⟨{ x with σ := σ2, bl := (reg st2.data .rax, n) :: x.bl }, _, fin _ hR' fun _ h ↦ List.mem_cons_of_mem _ h, ⟨rfl, rfl, rfl⟩, hgl, .inr ⟨by rw [hgr]; exact h0, by rw [hgr]⟩⟩

/-- **A call of `calloc`** for `n` zero bytes, the answer in the ghost `r`. -/
theorem stepCalloc {S n n1 n2 r : Nat} {lim : List (Nat × Nat × Nat)} {cts : List Nat} (hp : Placed code k) (he : LEntry c) (hca : CallocSpec c.rt S) (hSi : Fits c S) (hA : Pl k c A x fr F Q g st)
    (hok : libOk "calloc" A B S1 lim [(0, 16)] [(.rax, r)] fr = true) (hw : run code jumpTargets cts (gotW "calloc" A).i (gotW "calloc" A).S = some [⟨[], S1, .call "calloc" B.i⟩]) (hrt : A.ret = B.i)
    (hdi : S1.reg .rdi = some (.lit n1) ∧ S1.reg .rsi = some (.lit n2)) (hn : 0 < n ∧ n1 < 2 ^ 64 ∧ n2 < 2 ^ 64 ∧ n1 * n2 = n) (hQ : ∀ g', (∀ j, j ≠ 19 → j ≠ r → g' j = g j) → Q g') :
    Goes k s0 (fun st2 ↦ ∃ x' g2, Pl k c B x' fr F Q g2 st2 ∧ (x'.sp = x.sp ∧ x'.pf = x.pf ∧ x'.lines = x.lines) ∧ (∀ j, j ≠ 19 → j ≠ r → g2 j = g j) ∧
      ((g2 r = 0 ∧ (NullFrom s0 "calloc" st2 ∧ Host.refuses) ∧ x'.bl = x.bl) ∨ (g2 r ≠ 0 ∧ x'.bl = (g2 r, n) :: x.bl ∧ BytesAt st2.data.dmem (g2 r) (List.replicate n 0)))) st := by
  refine (Pl.enter hp he hA hok hw hrt).bind fun st1 ⟨g1, hA1, h19, hl, hm, hpc, hret, hS, hrsp⟩ ↦ ?_
  unfold libOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  refine Goes.cpsR (P := fun st2 ↦ ∃ σ2, st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ LSt c.dc 16 (Keep c x.σ st1.data.dmem) [(0, 16)] st1.data σ2 st2.data ∧
      ((reg st2.data .rax = 0 ∧ LRun c x.lines x.bl x.sp x.pf x.pv σ2 st2.data ∧ Host.refuses) ∨
        (Got c x.lines x.bl x.sp x.pf x.pv x.σ st1.data.dmem (reg st2.data .rax) n σ2 st2.data ∧ BytesAt st2.data.dmem (reg st2.data .rax) (List.replicate n 0))))
    (fun R cont ↦ hS.run.calloc hca hSi he hrsp hS.df hpc (by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hdi.1, show reg st1.data .rsi = _ from hm.regs .rsi _ hdi.2]
      show (BitVec.ofNat 64 n1).toNat * (BitVec.ofNat 64 n2).toNat = n
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn.2.1, Nat.mod_eq_of_lt hn.2.2.1]
      exact hn.2.2.2) hn.1 fun st2 σ2 a1 a2 a3 a4 ↦ cont st2 ⟨σ2, a1, a2, a3, a4⟩) ?_
  rintro st2 ⟨σ2, hpc2, hsv, hL, hans⟩ hre hr0
  have hL' : LSt c.dc 16 (KeepBut c x.σ st1.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16)] st1.data σ2 st2.data := hL.sub fun _ h ↦ h.1
  have hgr : gC [] [(.rax, r)] [] ((gotW "calloc" A).envAt k g1 st.data) st2.data r = reg st2.data .rax := by
    unfold gC
    rw [show ([(Reg64.rax, r)].find? fun q ↦ q.2 == r) = some (.rax, r) by simp]
  have hgl : ∀ j, j ≠ 19 → j ≠ r → gC [] [(.rax, r)] [] ((gotW "calloc" A).envAt k g1 st.data) st2.data j = g j := fun j h h' ↦
    (gC_res fun p hp ↦ by rw [List.mem_singleton.mp hp]; exact h').trans (hl j h)
  have fin : ∀ x' : Rx, x'.Run c st2.data → (∀ b ∈ x.bl, b ∈ x'.bl) → Pl k c B x' fr F Q (gC [] [(.rax, r)] [] ((gotW "calloc" A).envAt k g1 st.data) st2.data) st2 := fun x' hR' hb ↦
    TAt.backG hok.2 he hA1 h19 hm hS.run hS.df hrsp hL' (fun _ h ↦ (h.elim id id).elim) hsv (hpc2.trans hret) hok.1.1.1.2
      ⟨hS.after he hR' hL' (fun b hb' ↦ ⟨hb', hb b hb', fun _ _ ↦ ⟨id, id⟩⟩) hS.dep (fun _ h ↦ (h.elim id id).elim) hok.1.1.2, hQ _ hgl⟩
  rcases hans with ⟨h0, hR', why⟩ | ⟨⟨h0, hR', -⟩, hz⟩
  · exact .done ⟨{ x with σ := σ2 }, _, fin _ hR' fun _ h ↦ h, ⟨rfl, rfl, rfl⟩, hgl, .inl ⟨hgr.trans h0, ⟨⟨st1, ⟨hr0, hpc, hpc2.symm⟩, hre, by rw [hL.rsp, hrsp, BitVec.add_assoc]; rfl, h0⟩, why⟩, rfl⟩⟩
  · exact .done ⟨{ x with σ := σ2, bl := (reg st2.data .rax, n) :: x.bl }, _, fin _ hR' fun _ h ↦ List.mem_cons_of_mem _ h, ⟨rfl, rfl, rfl⟩, hgl, .inr ⟨by rw [hgr]; exact h0, by rw [hgr], by rw [hgr]; exact hz⟩⟩

/-- **A call of `free`** on the block `b` of the run; `bl'` are the blocks that stay, and `F` does not depend on `b`. -/
theorem stepFree {S : Nat} {lim : List (Nat × Nat × Nat)} {cts : List Nat} (hp : Placed code k) (he : LEntry c) (hfree : FreeSpec c.rt S) (hSi : Fits c S) (hA : Pl k c A x fr F Q g st)
    (hok : libOk "free" A B S1 lim [(0, 16)] [] fr = true) (hw : run code jumpTargets cts (gotW "free" A).i (gotW "free" A).S = some [⟨[], S1, .call "free" B.i⟩]) (hrt : A.ret = B.i)
    {b : Region} {j : Nat} (hdi : S1.reg .rdi = some (.var j)) (hj : j ≠ 19) (hgj : g j = b.1) (hb : b ∈ x.bl) {bl' : List Region} (hsub : bl'.Sublist x.bl) (hnb : b ∉ bl') (hd : Dep c bl' fr F)
    (hQ : ∀ g', (∀ j, j ≠ 19 → g' j = g j) → Q g') :
    Goes k s0 (fun st2 ↦ ∃ x' g2, Pl k c B x' fr F Q g2 st2 ∧ (x'.sp = x.sp ∧ x'.pf = x.pf ∧ x'.lines = x.lines) ∧ (∀ j, j ≠ 19 → g2 j = g j) ∧ x'.bl = bl') st := by
  refine (Pl.enter hp he hA hok hw hrt).bind fun st1 ⟨g1, hA1, h19, hl, hm, hpc, hret, hS, hrsp⟩ ↦ ?_
  unfold libOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  refine Goes.cps (P := fun st2 ↦ ∃ σ2, st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ LRun c x.lines bl' x.sp x.pf x.pv σ2 st2.data ∧
      LSt c.dc 16 (KeepBut c x.σ st1.data.dmem (InRange b.1 b.2) fun _ ↦ False) [(0, 16)] st1.data σ2 st2.data)
    (fun R cont ↦ hS.run.free hfree hSi he hrsp hS.df hpc ((hm.regs .rdi _ hdi).trans ((hl j hj).trans hgj)) hb hsub hnb fun st2 σ2 a1 a2 a3 a4 ↦ cont st2 ⟨σ2, a1, a2, a3, a4⟩) ?_
  rintro st2 ⟨σ2, hpc2, hsv, hR', hL⟩
  refine .done ⟨{ x with σ := σ2, bl := bl' }, g1, ?_, ⟨rfl, rfl, rfl⟩, hl, rfl⟩
  have h := TAt.backG (x := x) (res := []) (B := B) (P' := fun g d ↦ St c { x with σ := σ2, bl := bl' } fr F d ∧ Q g) hok.2 he hA1 h19 hm hS.run hS.df hrsp hL (fun q h ↦ .inl ⟨b, hb, h.resolve_right id⟩) hsv
    (hpc2.trans hret) hok.1.1.1.2 (by
      rw [gC_nil]
      exact ⟨hS.after he hR' hL (fun b' hb' ↦ ⟨hsub.subset hb', hb', fun q hq ↦ ⟨fun hq' ↦ hS.run.apart (hsub.subset hb') hb (fun e ↦ hnb (e ▸ hb')) hq hq', id⟩⟩) hd
        (fun q hq ↦ hS.run.block_ret he hb (hq.resolve_right id)) hok.1.1.2, hQ _ hl⟩)
  rw [gC_nil] at h
  exact h

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.stepMalloc
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.stepCalloc
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.stepFree
