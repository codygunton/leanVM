module

public import ProverAsm.Bus.X64.BodyKit.Callee
public import ProverAsm.Bus.X64.BodyKit.Run
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A walk from the present state: the frame, and the other regions that it reads and writes

Region `0` of a template is the frame (`frameSize` bytes from `frameBase`, 8 below the body's RSP). The others are what the template needs: the caller's objects, held blocks, GOT slots, constants.

- `ghosts`: a template's ghosts, `17` the frame's start and the others a list from `18` on.
- `Seen`: what a template asks of each other region. `tmpl_wf`: the environment is well formed.
- `ByteWord`: what a word of a template asks of memory. `frame_in`: for a word of the frame.
- `tmpl_walk`: the walk, from the values of the registers and words. `tmpl_leaf`: what the cut keeps at a leaf. `tmpl_reg`, `tmpl_word`: a register and a word of the frame there.
- `frame_regions`: the regions of a template whose one region is the frame.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut

set_option linter.unusedSectionVars false

@[expose] public section

/-- **A template's ghosts**: `17` is the frame's start, and `18 + i` is entry `i` of `vs`. -/
def ghosts [LocalArea] (m0 : MachineData) (vs : List (BitVec 64)) (j : Nat) : BitVec 64 := if j = 17 then frameBase m0 else vs.getD (j - 18) 0

/-- The frame's region. -/
abbrev frameReg [LocalArea] (m0 : MachineData) : BitVec 64 × Nat := (frameBase m0, frameSize)

/-- The region `r` with the number `n` is apart from the regions `rs`, whose numbers start at `m`, but for two that are only read. -/
def sepFrom (ro : List Nat) (n : Nat) (r : BitVec 64 × Nat) : Nat → List (BitVec 64 × Nat) → Prop
  | _, [] => True
  | m, r' :: rs => ((ro.contains n && ro.contains m) = true ∨ Apart r.1 r.2 r'.1 r'.2) ∧ sepFrom ro n r (m + 1) rs

/-- **The regions `rs` are pairwise apart, but for two that are only read** (`ro` has their numbers): the linker may give two constants the same bytes. The first region has the number `n`. -/
def SepRo (ro : List Nat) : Nat → List (BitVec 64 × Nat) → Prop
  | _, [] => True
  | n, r :: rs => sepFrom ro n r (n + 1) rs ∧ SepRo ro (n + 1) rs

/-- **What a template asks of a region that is not the frame**: data memory off the stack. -/
structure Seen (S : Nat) (m0 : MachineData) (d : DataMem) (r : BitVec 64 × Nat) : Prop where
  pos : 0 < r.2
  noWrap : NoWrap r.1 r.2
  map : Mapped d r.1 r.2
  stack : ∀ q, InRange r.1 r.2 q → ¬ scratchRet m0 S q

/-- **The `n` bytes at `a` are the low bytes of `v`**, as a template's word asks. -/
def ByteWord (d : DataMem) (a : BitVec 64) (n : Nat) (v : BitVec 64) : Prop := ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf v i)

end

public section

theorem sepFrom_at {ro : List Nat} {n : Nat} {r r' : BitVec 64 × Nat} : ∀ {rs : List (BitVec 64 × Nat)} {m j : Nat}, sepFrom ro n r m rs → rs[j]? = some r' →
    (ro.contains n && ro.contains (m + j)) = true ∨ Apart r.1 r.2 r'.1 r'.2
  | _ :: _, _, 0, h, e => by obtain rfl := Option.some.inj e; exact h.1
  | _ :: _, m, j + 1, h, e => by
    have := sepFrom_at h.2 (j := j) e
    rwa [show m + 1 + j = m + (j + 1) by omega] at this

theorem SepRo.at {ro : List Nat} {r r' : BitVec 64 × Nat} : ∀ {rs : List (BitVec 64 × Nat)} {n i j : Nat}, SepRo ro n rs → i < j → rs[i]? = some r → rs[j]? = some r' →
    (ro.contains (n + i) && ro.contains (n + j)) = true ∨ Apart r.1 r.2 r'.1 r'.2
  | _ :: _, n, 0, j + 1, h, _, e, e' => by
    obtain rfl := Option.some.inj e
    have := sepFrom_at h.1 (j := j) e'
    rwa [show n + 1 + j = n + (j + 1) by omega] at this
  | _ :: _, n, i + 1, j + 1, h, hl, e, e' => by
    have := SepRo.at h.2 (i := i) (j := j) (by omega) e e'
    rwa [show n + 1 + j = n + (j + 1) by omega, show n + 1 + i = n + (i + 1) by omega] at this

/-- Regions that are all apart. -/
theorem SepRo.of {ro : List Nat} : ∀ {rs : List (BitVec 64 × Nat)} {n : Nat}, (rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) → SepRo ro n rs
  | [], _, _ => trivial
  | r :: rs, n, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    refine ⟨?_, SepRo.of h2⟩
    have key : ∀ (l : List (BitVec 64 × Nat)) (m : Nat), (∀ r' ∈ l, Apart r.1 r.2 r'.1 r'.2) → sepFrom ro n r m l := fun l ↦ by
      induction l with
      | nil => exact fun _ _ ↦ trivial
      | cons x l ih => exact fun m hl ↦ ⟨.inr (hl x (.head _)), ih _ fun r' hr ↦ hl r' (.tail _ hr)⟩
    exact key rs _ h1

theorem ghosts_17 [LocalArea] (m0 : MachineData) (vs : List (BitVec 64)) : ghosts m0 vs 17 = frameBase m0 := rfl

theorem ByteWord.of {d : DataMem} {a v : BitVec 64} {n x : Nat} (h : WordAt d a n x) (hx : v.toNat = x) : ByteWord d a n v := fun _ hi ↦ by
  subst hx
  rw [h.byte hi]
  unfold Sym.byteOf
  rw [Nat.pow_mul]

theorem ByteWord.ofNat {d : DataMem} {a : BitVec 64} {x : Nat} (h : WordAt d a 8 x) : ByteWord d a 8 (BitVec.ofNat 64 x) := by
  refine .of h ?_
  have h2 : x < 256 ^ 8 := h.2 ▸ wordOf_lt_pow d a 8
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h2 (by decide))]

section
variable [LocalArea] [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f : Nat} {q : BitVec 64} {r : BitVec 64 × Nat} {d d' : DataMem}

omit [Kraken.Labels] in
theorem Seen.keep (h : Seen S m0 d r) (hd : ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q) : Seen S m0 d' r :=
  ⟨h.pos, h.noWrap, fun i hi ↦ by rw [hd _ (inRange_lt' hi)]; exact h.map i hi, h.stack⟩

omit [Kraken.Labels] in
/-- A part of such a region. -/
theorem Seen.part (h : Seen S m0 d r) {o k : Nat} (ho : o + k ≤ r.2) (hk : 0 < k) : Seen S m0 d (r.1 + BitVec.ofNat 64 o, k) := by
  have hw := h.noWrap
  unfold NoWrap at hw
  have hb : (r.1 + BitVec.ofNat 64 o).toNat = r.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hw' : NoWrap (r.1 + BitVec.ofNat 64 o) k := by unfold NoWrap; omega
  have hsub : ∀ q, InRange (r.1 + BitVec.ofNat 64 o) k q → InRange r.1 r.2 q := fun q hq ↦ by
    have := (inRange_iff hw').mp hq
    exact (inRange_iff h.noWrap).mpr (by omega)
  refine ⟨hk, hw', fun i hi ↦ ?_, fun q hq ↦ h.stack q (hsub q hq)⟩
  have := h.map (o + i) (by simp only at hi; omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

theorem frameReg_wrap : NoWrap (frameReg m0).1 (frameReg m0).2 := by
  have h1 := H.rsp
  have h2 := H.base_nat
  have h3 := H.room
  have h4 := H.depth
  show (frameBase m0).toNat + LocalArea.bytes + 8 ≤ _
  omega

/-- A byte of the frame's region is on the call's stack. -/
theorem frameReg_byte (hq : InRange (frameReg m0).1 (frameReg m0).2 q) : scratchRet m0 S q := by
  have h1 := H.rsp
  have h2 := H.base_nat
  have h3 := H.room
  have h4 := H.depth
  rw [inRange_iff (frameReg_wrap H)] at hq
  simp only [frameSize] at hq
  exact H.stkR.mpr (by omega)

theorem frameReg_apart (hr : Seen S m0 d r) : Apart (frameReg m0).1 (frameReg m0).2 r.1 r.2 :=
  Fragment.apart_of_disjoint (Nat.zero_lt_succ _) hr.pos (frameReg_wrap H) hr.noWrap fun q hq hq' ↦ hr.stack q hq' (frameReg_byte H hq)

/-- The frame is data memory at each cut. -/
theorem frameReg_map (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) : Mapped m.dmem (frameReg m0).1 (frameReg m0).2 := fun _ hi ↦
  h.stk_map H (frameReg_byte H (inRange_lt' hi))

end

section
variable [LocalArea] [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f f' : Nat} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st st' : MachineState}
  {rs : List (BitVec 64 × Nat)}

section
variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **The environment of a template is well formed**: its regions are the frame and `rs`. -/
theorem tmpl_wf (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : SepRo A.ro 1 rs) : (A.envAt k g st.data).WFRo := by
  have h1 : ∀ r ∈ A.regions g, Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := fun r hr' ↦ by
    rw [hrs] at hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨frameReg_map H h, frameReg_wrap H⟩
    · exact ⟨(hr r hr').map, (hr r hr').noWrap⟩
  -- Two regions of which the first is written.
  have key : ∀ {i j : Nat} {r r' : BitVec 64 × Nat}, i < j → i ∉ A.ro ∨ j ∉ A.ro → (A.regions g)[i]? = some r → (A.regions g)[j]? = some r' → Apart r.1 r.2 r'.1 r'.2 := fun {i j r r'} hl hn e e' ↦ by
    rw [hrs] at e e'
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj e
      exact frameReg_apart H (hr r' (List.mem_of_getElem? e'))
    | succ i =>
      refine (hp.at (by omega) e e').resolve_left fun hc ↦ ?_
      simp only [Bool.and_eq_true, List.contains_iff_mem, Nat.add_comm 1] at hc
      exact hn.elim (· hc.1) (· hc.2)
  exact {
    noWrap := fun r b n hb ↦ (h1 _ (List.mem_of_getElem? hb)).2
    mapped := fun r b n hb ↦ (h1 _ (List.mem_of_getElem? hb)).1
    disjointOf := fun r r' b b' n n' hro hne hb hb' ↦ by
      rcases Nat.lt_trichotomy r r' with hl | hl | hl
      · exact key hl (.inl hro) hb hb'
      · exact absurd hl hne
      · exact (key hl (.inr hro) hb' hb).symm }

/-- **A walk from a template with the frame and the regions `rs`.** -/
theorem tmpl_walk (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) {code : List Directive} (hpl : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat}
    {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : SepRo A.ro 1 rs) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st)
    {R : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine walk_step hpl hw hpc (tmpl_wf H h hrs hr hp) (Cut2.match_of hregs (fun w hw i hi ↦ ?_) hlab hal hv hb) hret hs cont
  have := hwords w hw i hi
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this

/-- **What a cut keeps at a leaf of such a walk** that writes the ranges `lim`: in the frame, and in regions that lie in `rw` or in held blocks. RSP is at offset `o` of region `0`, `f'` below the entry's. -/
theorem tmpl_leaf (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st.data) (hrs : A.regions g = frameReg m0 :: rs)
    (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r) (hp : SepRo A.ro 1 rs) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat}
    (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = depth m0 + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ frameSize) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRegions rw q ∨ InRegions own q)) :
    KeptAt rt S σ T pool wp tb cell sc f' blocks W m0 σ' lines' own st'.data ∧ FrSame m0 (frOf lim) st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) →
        st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hb : (A.regions g)[0]? = some (frameReg m0) := by rw [hrs]; rfl
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 f' := by
    have h0 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) := hl.1.regs .rsp _ hsp
    have h1 : (A.envAt k g st.data).base 0 = frameBase m0 := by
      show (((A.regions g)[0]?).map (·.1)).getD 0 = _
      rw [hb]
      rfl
    have h2 := H.rsp
    have h3 := H.base_nat
    have h4 := H.room
    have h5 := H.depth
    rw [h0, h1, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3, H.sub (by omega)]
    omega
  exact leaf_keep H h (env := A.envAt k g st.data) rfl rfl (tmpl_wf H h hrs hr hp) hb hl.1 hrsp hw hlim

omit [Host] H in
/-- A template whose one region is the frame. -/
theorem frame_regions (hA : A.rs = [(17, frameSize)]) (hg : g 17 = frameBase m0) : A.regions g = frameReg m0 :: [] := by
  show A.rs.map _ = _
  rw [hA]
  show [(g 17, frameSize)] = _
  rw [hg]

/-- A word of the frame at a leaf. -/
theorem tmpl_word (hrs : A.regions g = frameReg m0 :: rs) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat} {v : Sym} (h : hasWord A lf.S 0 (o + 8) v = true) :
    WordAt st'.data.dmem (gf m0 o) 8 (v.eval (A.envAt k g st.data)).toNat := by
  have h1 := leaf_word hl.1 h (show (A.regions g)[0]? = some (frameReg m0) by rw [hrs]; rfl)
  rw [← H.slot]
  exact h1

/-- What a word of the frame asks of memory. -/
theorem frame_in (hrs : A.regions g = frameReg m0 :: rs) {d : DataMem} {o n : Nat} {v : BitVec 64} (h : ByteWord d (gf m0 o) n v) :
    ByteWord d ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8)) n v := by
  have hb : (A.envAt k g st.data).base 0 = frameBase m0 := by
    show (((A.regions g)[0]?).map (·.1)).getD 0 = _
    rw [hrs]
    rfl
  rw [hb, H.slot]
  exact h

/-- The value of a pointer into the frame. -/
theorem frame_ptr (hrs : A.regions g = frameReg m0 :: rs) (o : Nat) : (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (A.envAt k g st.data) = gf m0 o := by
  have hb : (A.envAt k g st.data).base 0 = frameBase m0 := by
    show (((A.regions g)[0]?).map (·.1)).getD 0 = _
    rw [hrs]
    rfl
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
  rw [hb, BitVec.ofInt_natCast, H.slot]

end

omit [Host] in
/-- The base of the region after the frame with the number `i`. -/
theorem base_at [Host] {d : MachineData} {i : Nat} {r : BitVec 64 × Nat} (hrs : A.regions g = frameReg m0 :: rs) (hi : rs[i]? = some r) : (A.envAt k g d).base (i + 1) = r.1 := by
  show (((A.regions g)[i + 1]?).map (·.1)).getD 0 = _
  rw [hrs, List.getElem?_cons_succ, hi]
  rfl

/-- A register at a leaf. -/
theorem tmpl_reg {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {r : Reg64} {v : Sym} (h : lf.S.reg r = some v) : reg st'.data r = v.eval (A.envAt k g st.data) := hl.1.regs r v h

end

end

end ProverAsm.Bus.X64.BodyKit

