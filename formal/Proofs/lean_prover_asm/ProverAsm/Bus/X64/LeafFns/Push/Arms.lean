module

public import ProverAsm.Bus.X64.LeafFns.Push.Steps
public import ProverAsm.Bus.X64.LeafFns.Push.Start
public import ProverAsm.Bus.X64.LeafFns.Jump
import ProverAsm.Contract.Prove.ImageTransform
import all ProverAsm.Bus.X64.LeafFns.Push.Cuts
import ProverAsm.Heavy

/-!
# `leaf::push_terms`: the jump on the coordinate's tag, and its arms

- `jump`: from the entry to the arm of the coordinate's tag;
- `coord_now`: the coordinate in each later memory of the call;
- `call_arm`: the five arms that call `add_term`; `const_arm`: `Const`.
-/

namespace ProverAsm.Bus.X64.LeafFns.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LeafFns.Mul
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks inRegions_nil vblk)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq load_usize)
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord addTerm pushTerms)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt e_usize usize_e)
open ProverAsm.Bus.X64.LeafFns.Add (addTermLabel AddTo el ofNat_toNat_lt)
open ProverX64V3Clmul.Bus.LeafPushTerms

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- The header's words and the constant's, from the entry's memory. -/
def σE : List (Nat × Sym) := [(30, .load 1 0 8), (40, .load 1 8 8), (33, .load 1 16 8), (53, .load 2 0 8), (54, .load 2 8 8), (55, .load 2 16 8)]

/-- An edge that writes `lim`. -/
def eg (A B : Cut2) (σs : List (Nat × Sym)) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOk2 σs A B 7 S lim && edgeCk 112 7 [1, 2] A B σs 7 lim

/-- The constant plus `w` times the `Const`'s value. -/
def σK : List (Nat × Sym) := (List.range 3).map fun l ↦ (53 + l, mulLk (fun l ↦ .load 3 (8 * l) 8) (.load 4 8 8) (fun l ↦ .var (53 + l)) l)

/-- `w`, and its product by the word `o` of the coordinate. -/
def wS (l : Nat) : Sym := .load 3 (8 * l) 8
def wM (o l : Nat) : Sym := mulL (fun l ↦ .load 3 (8 * l) 8) (.load 4 o 8) l

/-- The words of a term in the frame. -/
def tmW (fs : List (Nat × Sym)) (cs : Nat → Sym) : List (Nat × Sym) := fs ++ (List.range 3).map fun l ↦ (40 + 8 * l, cs l)

/-- The check of an arm that calls `add_term`. -/
def ckA (t : Nat) (Sy : SState) (fs : List (Nat × Sym)) (cs : Nat → Sym) : Bool :=
  callOk2 [] [] resH (arm t) (done t) 7 Sy [(0, 0, 112)] [(1, 0, 24)] [] && callCk 112 7 [1, 2] (arm t) (done t) [] [] resH Sy [(0, 0, 112)] [(1, 0, 24)] &&
    el (arm t) Sy 1 [.var 30, .var 40, .var 33] && decide (Sy.reg .rdi = some (.ptr 1 0)) && decide (Sy.reg .rsi = some (.ptr 0 16)) && wr Sy 0 (tmW fs cs)

def fs1 : List (Nat × Sym) := [(16, .lit 0), (24, .load 4 8 8)]
def fs3 : List (Nat × Sym) := [(16, .lit 1), (24, .load 4 8 8), (32, .load 4 16 8)]
def fs4 : List (Nat × Sym) := [(16, .lit 2)]
def fs5 : List (Nat × Sym) := [(16, .lit 0), (24, .bin .add .W64 (.load 4 8 8) (.var 3))]

theorem ckJ : (eg (e1 0) (arm 0) σE wE0.S0 [(0, 0, 112)] && eg (e1 1) (arm 1) σE wE1.S0 [(0, 0, 112)] && eg (e1 2) (arm 2) σE wE2.S0 [(0, 0, 112)] &&
    eg (e1 3) (arm 3) σE wE3.S0 [(0, 0, 112)] && eg (e1 4) (arm 4) σE wE4.S0 [(0, 0, 112)] && eg (e1 5) (arm 5) σE wE5.S0 [(0, 0, 112)] &&
    eg (e1 6) (arm 6) σE wE6.S0 [(0, 0, 112)]) = true := by decide +kernel

theorem ckK : eg (arm 0) (done 0) σK w0.S0 [(2, 0, 24)] = true := by decide +kernel
theorem ck1 : ckA 1 w1.S0 fs1 wS = true := by decide +kernel
theorem ck2 : ckA 2 w2.S0 fs1 (wM 16) = true := by decide +kernel
theorem ck3 : ckA 3 w3.S0 fs3 (wM 24) = true := by decide +kernel
theorem ck4 : ckA 4 w4.S0 fs4 wS = true := by decide +kernel
theorem ck5 : ckA 5 w5.S0 fs5 wS = true := by decide +kernel

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ : RtState} {m : MachineData} {gv r0 : List Blk}
  {r : Array Term × E} {c : Coord} {w : E} {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState} {t : Nat}

/-! ## The jump -/

/-- The header's ghosts, loaded. -/
theorem hdr_ghosts {d : DataMem} {env : Env} (hm : env.mem0 = d) (b1 : env.base 1 = reg m .rcx) (b2 : env.base 2 = reg m .r8)
    (ht : TermsAt d (reg m .rcx) tp ts) (hc : UsizeAt d (reg m .rcx) cap) (hk : BytesAt d (reg m .r8) kc.toBytes) :
    HdP (ts, kc) (gOf σE env) d ∧ blG (gOf σE env) = vblk tp 48 cap := by
  subst hm
  obtain ⟨v1, v2, v3, v4, u1, u2, ha⟩ := terms_arr ht hc
  have l0 : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 cap := load_usize (by rw [b1, BitVec.add_zero]; exact hc)
  have l1 : (Sym.load 1 8 8).eval env = BitVec.ofNat 64 tp.toNat := load_usize (by rw [b1]; exact u1)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at l1
  have l2 : (Sym.load 1 16 8).eval env = BitVec.ofNat 64 ts.size := load_usize (by rw [b1]; exact u2)
  have lk : ∀ l < 3, (Sym.load 2 (8 * l) 8).eval env = BitVec.ofNat 64 (limbW kc l) := fun l hl ↦ load_usize (by rw [b2]; exact e_usize hk hl)
  have g30 : gOf σE env 30 = BitVec.ofNat 64 cap := l0
  have g40 : gOf σE env 40 = tp := l1
  have hct : (BitVec.ofNat 64 cap).toNat = cap := ofNat_toNat_lt (by omega)
  refine ⟨⟨l2, by rw [g30, hct]; exact v1, by rw [g30, hct]; exact v2, by rw [g40]; exact v3, by rw [g40]; exact v4, fun l hl ↦ ?_, by rw [g40]; exact ha⟩, ?_⟩
  · interval_cases l
    · exact lk 0 (by decide)
    · exact lk 1 (by decide)
    · exact lk 2 (by decide)
  · unfold blG
    rw [g30, g40, hct]

theorem jt_target (hp : Placed code k) (ht : t < 7) : Kraken.label! (pushTermsArms.getD t "") = Host.addrOf (k + armI t) := by
  interval_cases t
  · exact hp.label (j := 17) rfl
  · exact hp.label (j := 127) rfl
  · exact hp.label (j := 55) rfl
  · exact hp.label (j := 91) rfl
  · exact hp.label (j := 52) rfl
  · exact hp.label (j := 132) rfl
  · exact hp.label (j := 154) rfl

/-- The edge of the jump. -/
theorem jump_edge (hp : Placed code k) (C : (pm rt S σ m (vblk tp 48 cap) r0).Ok) (ht7 : t < 7) (ht : TermsAt m.dmem (reg m .rcx) tp ts) (hc : UsizeAt m.dmem (reg m .rcx) cap)
    (hk : BytesAt m.dmem (reg m .r8) kc.toBytes) (hjt : ProverX64V3Clmul.Shim.RelJtAt m.dmem pushTermsJT pushTermsArms)
    (hA : AtO (pm rt S σ m (vblk tp 48 cap) r0) k 7 [1, 2] (e1 t) (fun _ ↦ vblk tp 48 cap) (fun _ d ↦ Arr d tp ts) (entryG m 112 labs) ⟨m, Host.addrOf k⟩)
    (hm : Match ((e1 t).envAt k (entryG m 112 labs) m) Sy st1.data)
    (hpc : Stop.Ok ((e1 t).envAt k (entryG m 112 labs) m) k st1 (.jmpAt (.bin .add .W64 (.label jtL) (.un (.sext .W32) .W64 (.load 5 (4 * t) 4)))))
    (hck : eg (e1 t) (arm t) σE Sy [(0, 0, 112)] = true) :
    ∃ g, AtO (pm rt S σ m (vblk tp 48 cap) r0) k 7 [1, 2] (arm t) blG (HdP (ts, kc)) g st1 := by
  simp only [eg, Bool.and_eq_true] at hck
  have b1 : ((e1 t).envAt k (entryG m 112 labs) m).base 1 = reg m .rcx := e0_base (r := 0) t rfl
  have b2 : ((e1 t).envAt k (entryG m 112 labs) m).base 2 = reg m .r8 := e0_base (r := 1) t rfl
  have b5 : ((e1 t).envAt k (entryG m 112 labs) m).base 5 = addrOf jtL := e0_base (r := 4) t rfl
  obtain ⟨hH, hb⟩ := hdr_ghosts (env := (e1 t).envAt k (entryG m 112 labs) m) rfl b1 b2 ht hc hk
  have hpc' : st1.pc = Host.addrOf (k + (arm t).i) :=
    (hpc.trans (jump_to (j := t) (o := 4 * t) (env := (e1 t).envAt k (entryG m 112 labs) m) hjt ht7 (by omega) rfl b5)).trans (jt_target hp ht7)
  refine ⟨_, AtO.edge (bl' := blG) (P' := HdP (ts, kc)) C hA hm hpc' hck.1 hck.2 fun σ' H ↦ ?_⟩
  show HeldO _ (blG (gOf σE _)) [] _ σ' _
  rw [hb]
  refine H.move .rfl opIn_nil fun d hd ↦ ?_
  have ha : Arr d tp ts := H.box d hd
  have g40 : gOf σE ((e1 t).envAt k (entryG m 112 labs) m) 40 = tp := by
    have h1 := (terms_arr ht hc).2.2.2.2.1
    have : (Sym.load 1 8 8).eval ((e1 t).envAt k (entryG m 112 labs) m) = BitVec.ofNat 64 tp.toNat := load_usize (by rw [b1]; exact h1)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this
  exact ⟨hH.len, hH.le, hH.lt, hH.ne, hH.al, hH.k, by rw [g40]; exact ha⟩

/-- **The jump**: from the entry to the arm of the tag. -/
theorem jump (hp : Placed code k) (C : (pm rt S σ m (vblk tp 48 cap) r0).Ok) (ht7 : t < 7) (ht : TermsAt m.dmem (reg m .rcx) tp ts) (hc : UsizeAt m.dmem (reg m .rcx) cap)
    (hk : BytesAt m.dmem (reg m .r8) kc.toBytes) (hjt : ProverX64V3Clmul.Shim.RelJtAt m.dmem pushTermsJT pushTermsArms)
    (hA : AtO (pm rt S σ m (vblk tp 48 cap) r0) k 7 [1, 2] (e1 t) (fun _ ↦ vblk tp 48 cap) (fun _ d ↦ Arr d tp ts) (entryG m 112 labs) ⟨m, Host.addrOf k⟩) :
    Eventually (step1 Host.exe) (fun st1 ↦ ∃ g, AtO (pm rt S σ m (vblk tp 48 cap) r0) k 7 [1, 2] (arm t) blG (HdP (ts, kc)) g st1) ⟨m, Host.addrOf k⟩ := by
  have hk' := ckJ
  simp only [Bool.and_eq_true] at hk'
  obtain ⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hk'
  interval_cases t
  · exact At2.walk hp hA (cuts := cuts) (jt := J) wE0 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (jump_edge hp C ht7 ht hc hk hjt hA hm hpc k0), trivial⟩
  · exact At2.walk hp hA (cuts := cuts) (jt := J) wE1 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (jump_edge hp C ht7 ht hc hk hjt hA hm hpc k1), trivial⟩
  · exact At2.walk hp hA (cuts := cuts) (jt := J) wE2 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (jump_edge hp C ht7 ht hc hk hjt hA hm hpc k2), trivial⟩
  · exact At2.walk hp hA (cuts := cuts) (jt := J) wE3 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (jump_edge hp C ht7 ht hc hk hjt hA hm hpc k3), trivial⟩
  · exact At2.walk hp hA (cuts := cuts) (jt := J) wE4 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (jump_edge hp C ht7 ht hc hk hjt hA hm hpc k4), trivial⟩
  · exact At2.walk hp hA (cuts := cuts) (jt := J) wE5 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (jump_edge hp C ht7 ht hc hk hjt hA hm hpc k5), trivial⟩
  · exact At2.walk hp hA (cuts := cuts) (jt := J) wE6 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (jump_edge hp C ht7 ht hc hk hjt hA hm hpc k6), trivial⟩

/-! ## The coordinate -/

omit [Host] in
/-- **What holds of the inputs holds in a memory that keeps those that are mapped.** -/
theorem inputs_now {m : DataMem} {Q : DataMem → Prop} (hQ : ∀ d, (∀ q, inputs q → d.get? q = m.get? q) → Q d) {d : DataMem}
    (hd : ∀ q, inputs q → (m.get? q).isSome → d.get? q = m.get? q) : ∃ d', Sub d' d ∧ Q d' := by
  refine ⟨without d fun q ↦ inputs q ∧ (m.get? q).isNone, without_sub _ _, hQ _ fun q hq ↦ ?_⟩
  rw [without_get]
  by_cases hm : (m.get? q).isNone
  · rw [ite_eq_left ⟨hq, hm⟩]
    exact (Option.isNone_iff_eq_none.mp hm).symm
  · rw [ite_eq_right fun h ↦ hm h.2]
    exact hd q hq (by cases h : m.get? q <;> simp_all)

/-- **The coordinate** in a memory of the call. -/
theorem coord_now (F : Fx (pm rt S σ m gv r0) inputs) (hin : ∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → TCoordAt d (reg m .rdi) c)
    {bl op : List Blk} {P : DataMem → Prop} {σ1 : RtState} {d : MachineData} (H : HeldO (pm rt S σ m gv r0) bl op P σ1 d) : TCoordAt d.dmem (reg m .rdi) c := by
  obtain ⟨d', h1, h2⟩ := inputs_now hin (d := d.dmem) fun q hq hs ↦ same H (F.c q hq hs)
  exact TCoordAt.mono h1 _ _ h2

omit [Host] in
/-- A scalar of the base field, loaded. -/
theorem load_K [Kraken.Labels] {env : Env} {rg o : Nat} {b : BitVec 64} {x : K} (hb : env.base rg = b) (h : BytesAt env.mem0 (off b o) x.toBytes) :
    (Sym.load rg o 8).eval env = x.lane.toBitVec := by
  have hx : x.lane.toNat.toUInt64 = x.lane := UInt64.ofNat_toNat
  have hu : UsizeAt env.mem0 (off b o) x.lane.toNat := ⟨UInt64.toNat_lt _, by rw [hx]; exact h⟩
  exact (load_usize (v := x.lane.toNat) (by rw [hb]; exact hu)).trans (lane_word _)

/-! ## The arms that call `add_term` -/

/-- A word of the term in the frame. -/
theorem frame_word (hA : AtO (pm rt S σ m gv r0) k 7 [1, 2] (arm t) blG (HdP r) g st) (hm : Match ((arm t).envAt k g st.data) Sy st1.data)
    {vs : List (Nat × Sym)} (h : wr Sy 0 vs = true) {o v : Nat} {x : Sym} (hv : (16 + o, x) ∈ vs) (ho : o + 8 ≤ 48)
    (hx : x.eval ((arm t).envAt k g st.data) = BitVec.ofNat 64 v) (hlt : v < 2 ^ 64) : UsizeAt st1.data.dmem (off (off (pm rt S σ m gv r0).base 16) o) v := by
  have hb : ((arm t).envAt k g st.data).regions[0]? = some ((pm rt S σ m gv r0).base, 120) := by
    show some (g 17, 120) = _
    rw [AtO.base0 hA]
  have := wrote hm hb h hv (by omega)
  rw [hx, ofNat_toNat_lt hlt] at this
  rwa [off_off]

/-- **An arm's call**: the term `tm` in the frame, its words `fs` and its coefficient's `cs`. -/
theorem call_arm (C : (pm rt S σ m gv r0).Ok) (hadd : AddTo Stp rt Sc) (hSc : Sc + 112 ≤ S) (hp : Placed code k) (ht : t < 7)
    (hA : AtO (pm rt S σ m gv r0) k 7 [1, 2] (arm t) blG (HdP r) g st) (hm : Match ((arm t).envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok ((arm t).envAt k g st.data) k st1 (.call addTermLabel 145)) {fs : List (Nat × Sym)} {cs : Nat → Sym}
    (hck : ckA t Sy fs cs = true) {s : ProverAsm.Model.Bus.Leaves.Source} {x : E} (hx : ∀ l < 3, (cs l).eval ((arm t).envAt k g st.data) = BitVec.ofNat 64 (limbW x l))
    (hs : (∀ o v y, (16 + o, y) ∈ fs → o + 8 ≤ 48 → y.eval ((arm t).envAt k g st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 →
        UsizeAt st1.data.dmem (off (off (pm rt S σ m gv r0).base 16) o) v) →
      match s with
      | .col i => UsizeAt st1.data.dmem (off (pm rt S σ m gv r0).base 16) 0 ∧ UsizeAt st1.data.dmem (off (off (pm rt S σ m gv r0).base 16) 8) i
      | .prod i j => UsizeAt st1.data.dmem (off (pm rt S σ m gv r0).base 16) 1 ∧ UsizeAt st1.data.dmem (off (off (pm rt S σ m gv r0).base 16) 8) i ∧
          UsizeAt st1.data.dmem (off (off (pm rt S σ m gv r0).base 16) 16) j
      | .index => UsizeAt st1.data.dmem (off (pm rt S σ m gv r0).base 16) 2)
    (h51 : r.1.size < 2 ^ 51) : Eventually (step1 Host.exe) (Done Stp rt S σ m gv (addTerm r.1 (s, x), r.2)) st1 := by
  simp only [ckA, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hck
  have hc : ∀ l < 3, UsizeAt st1.data.dmem (off (off (pm rt S σ m gv r0).base 16) (24 + 8 * l)) (limbW x l) := fun l hl ↦
    frame_word hA hm k6 (by
      refine List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, ?_⟩)
      rw [show 40 + 8 * l = 16 + (24 + 8 * l) by omega]) (by omega) (hx l hl) (limbW_lt _ _)
  have htm : TermAt st1.data.dmem (off (pm rt S σ m gv r0).base 16) (s, x) :=
    ⟨hs fun o v y hy ho he hv ↦ frame_word hA hm k6 (List.mem_append_left _ hy) ho he hv, usize_e fun l hl ↦ by rw [off_off]; exact hc l hl⟩
  refine Eventually.bind (add_leaf C hadd hSc hA hm hpc k1 k2 k3 k4 k5 htm h51) fun st2 h ↦ ?_
  rcases h with ⟨g', hB⟩ | h
  · exact fin hp C ht hB
  · exact .done _ (.inr h)

end

#guard_axioms jump
#guard_axioms call_arm

end ProverAsm.Bus.X64.LeafFns.Push
