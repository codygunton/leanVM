module

public import ProverAsm.Bus.X64.Balance.Leaves.Parts
public import ProverAsm.Bus.X64.Balance.AtPoint
public import ProverAsm.Whir.Open.Free
import ProverAsm.Bus.X64.Balance.Site
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# Walks of `leaf::prove_balance` with blocks and constants (x86-64)

`tm`: a template whose region 0 is the frame. The regions after it are first parts of held blocks, then constants, which the code only reads.

- `tm_walk`: the walk from such a template. Its regions are well formed by where they are: `OwnPart` in a held block, or among the constants of the call (`roRs`).
- `tm_leaf`, in the walk's continuation: what a leaf keeps. `Body`, the frame outside the ranges that the walk writes, and every byte off the stack outside the regions that it writes.
- `stay_of`: that as a `Stay`.
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Statement.Whir (proverStateBytes)

@[expose] public section

/-- **A template**: region 0 is the frame; the regions of the sizes `ns` have their bases at the ghosts from 18 on, and those after the first `w` are only read. The values' ghosts start at 40. -/
def tm (i : Nat) (ns : List Nat) (w : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (labels : List (Label × Nat) := []) (ret : Nat := 0) (vregs : List (RegMm × List Sym) := []) (bounds : List (Sym × Nat) := []) (al : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  rs := (17, 2536) :: ns.mapIdx fun j n ↦ (18 + j, n)
  regs := (.rsp, .ptr 0 8) :: regs
  words := words
  labels := labels
  ro := (List.range (ns.length - w)).map (· + (w + 1))
  ret := ret
  vregs := vregs
  bounds := bounds
  aliases := al

/-- The ghosts of a template: the frame's base, the regions' bases, the values. -/
def gh (m0 : MachineData) (rs : List (BitVec 64 × Nat)) (vs : List (BitVec 64)) (j : Nat) : BitVec 64 :=
  if j = 17 then rspOf m0 - BitVec.ofNat 64 2464 else if j < 40 then (rs.getD (j - 18) (0, 0)).1 else vs.getD (j - 40) 0

/-- Value `i` of a template. -/
abbrev va (i : Nat) : Sym := .var (40 + i)

/-- **A part of a held block.** -/
def OwnPart (own : List (BitVec 64 × Nat)) (r : BitVec 64 × Nat) : Prop := ∃ W ∈ own, ∃ o, r.1 = off W.1 o ∧ o + r.2 ≤ W.2 ∧ 0 < r.2

/-- **A region that a walk only reads**: a constant, or the slot of a function of the library. -/
def RoR [Kraken.Labels] (r : BitVec 64 × Nat) : Prop := (r ∈ roRs ∧ 0 < r.2) ∨ ∃ l ∈ runtimeSyms, r = (gotAddr l, 8)

/-- The ranges that a walk may write: in the frame below the pushed registers, or in one of the first regions, which has the size `ns` says. -/
def limOk (ns : List Nat) (w : Nat) (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun p ↦ if p.1 = 0 then Nat.ble (p.2.2 + 40) 2456 else Nat.ble p.1 w && Nat.ble p.2.2 (ns.getD (p.1 - 1) 0)

/-- **What a leaf of a walk keeps**, whose ranges are `lim` and whose first regions are `rw`. -/
structure Kp [Kraken.Labels] (c : Call) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own rw : List (BitVec 64 × Nat)) (lim : List (Nat × Nat × Nat)) (δ : Nat) (m m' : MachineData) : Prop where
  body : Body c σ' lines own δ m'
  fr : FrSame c.m0 2456 (2456 + 8 + 64) (frOf lim) m.dmem m'.dmem
  off : ∀ q, ¬ scratchRet c.m0 c.S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ r, rw[p.1 - 1]? = some r → ¬ InRange r.1 r.2 q) → m'.dmem.get? q = m.dmem.get? q

end

public section

theorem tm_regionsG {i w ret : Nat} {ns : List Nat} {regs : List (Reg64 × Sym)} {words : List Write} {labels : List (Label × Nat)} {vregs : List (RegMm × List Sym)} {bounds : List (Sym × Nat)} {al : List (Sym × Nat × Int)} {m0 : MachineData}
    {rs : List (BitVec 64 × Nat)} {vs : List (BitVec 64)} (hns : ns = rs.map (·.2)) (hl : rs.length ≤ 20) :
    (tm i ns w regs words labels ret vregs bounds al).regions (gh m0 rs vs) = frameReg m0 2456 64 :: rs := by
  subst hns
  show ((17, 2536) :: (rs.map (·.2)).mapIdx fun j n ↦ (18 + j, n)).map (fun p ↦ (gh m0 rs vs p.1, p.2)) = _
  rw [List.map_cons]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx]
  have : j < 20 := by omega
  unfold gh
  rw [ite_eq_right (show ¬ 18 + j = 17 by omega), ite_eq_left (show 18 + j < 40 by omega), show 18 + j - 18 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem tm_regions {i w ret : Nat} {ns : List Nat} {regs : List (Reg64 × Sym)} {words : List Write} {labels : List (Label × Nat)} {vregs : List (RegMm × List Sym)} {bounds : List (Sym × Nat)} {m0 : MachineData}
    {rs : List (BitVec 64 × Nat)} {vs : List (BitVec 64)} (hns : ns = rs.map (·.2)) (hl : rs.length ≤ 20) :
    (tm i ns w regs words labels ret vregs bounds).regions (gh m0 rs vs) = frameReg m0 2456 64 :: rs := tm_regionsG hns hl

section
variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData} {r r' W : BitVec 64 × Nat} {q : BitVec 64}

omit [Kraken.Labels] in
/-- Apart blocks have apart parts, an empty part too. -/
theorem apart_part {a b : BitVec 64} {n n' o k : Nat} (h : Apart a n b n') (hn : a.toNat + n < 2 ^ 64) (ho : o + k ≤ n) : Apart (off a o) k b n' := by
  unfold Apart at *
  rw [off, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A part of a held block as a region. -/
theorem ownPart_seen (hE : AtEntry c) (b : Body c σ' lines own δ m) (h : OwnPart own r) : Seen c.S c.m0 64 m.dmem r := by
  obtain ⟨W, hW, o, h1, h2, h3⟩ := h
  have := (own_seen hE.home hE.args b.call hW (k := W.2) le_rfl (by omega)).part (o := o) (k := r.2) h2 h3
  rwa [show r = (off W.1 o, r.2) from Prod.ext h1 rfl]

theorem ownPart_own (b : Body c σ' lines own δ m) (h : OwnPart own r) (hq : InRange r.1 r.2 q) : ∃ W ∈ own, InRange W.1 W.2 q := by
  obtain ⟨W, hW, o, h1, h2, h3⟩ := h
  obtain ⟨-, hw, -⟩ := own_live b.call hW
  refine ⟨W, hW, ?_⟩
  have hw : W.1.toNat + W.2 ≤ 2 ^ 64 := hw
  have e : (off W.1 o).toNat = W.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [h1] at hq
  have := (inRange_iff (show (off W.1 o).toNat + r.2 ≤ 2 ^ 64 by omega)).mp hq
  exact (inRange_iff hw).mpr (by omega)

/-- A held block's byte is in none of the constants. -/
theorem own_ro (hE : AtEntry c) (b : Body c σ' lines own δ m) (hW : W ∈ own) (hq : InRange W.1 W.2 q) : ¬ InRegions roRs q := fun hx ↦ by
  obtain ⟨h1, h2, -, -⟩ := (roAt_entry hE).free q hx
  obtain ⟨r, hr, hin⟩ := hx
  have hm := mapped_in ((roAt_entry hE).map r hr) hin
  rcases b.call.own_src hW hq with (hx | hx | ⟨i, hi, hx⟩) | ⟨x, hx, hin'⟩
  · exact h1 hx
  · exact not_none_of_some hm hx
  · exact h2 (inRegions_app.mpr (.inl (line_region hi hx)))
  · exact h2 (inRegions_app.mpr (.inr ⟨x, List.mem_cons_of_mem _ hx, hin'⟩))

/-- The constants as regions. -/
theorem ro_seen (hE : AtEntry c) (b : Body c σ' lines own δ m) (hr : r ∈ roRs) (h0 : 0 < r.2) (hargs : ∀ i < 64, ¬ InRegions roRs (off (off (rspOf c.m0) 8) i)) : Seen c.S c.m0 64 m.dmem r := by
  have R := roAt_entry hE
  have hnw := (R.off r hr).1.1
  exact ⟨h0, hnw, fun i hi ↦ (R.now hE.home b.call ⟨r, hr, inRange_lt' hi⟩).2.1, fun q hq ↦ (R.now hE.home b.call ⟨r, hr, hq⟩).2.2.2.2.2, fun i hi hq ↦ hargs i hi ⟨r, hr, hq⟩⟩

omit [Kraken.Labels] in
/-- The stack arguments are in no constant. -/
theorem args_ro [Kraken.Labels] (h : AtEntry c) : ∀ i < 64, ¬ InRegions roRs (off (off (rspOf c.m0) 8) i) := fun i hi ⟨r, hr, hin⟩ ↦ by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hro, -⟩ := h.call.pre
  have hr0 : (off (rspOf c.m0) 8, 64) ∈ (off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] := List.mem_cons_self
  have hi' : InRange (off (rspOf c.m0) 8) 64 (off (off (rspOf c.m0) 8) i) := inRange_lt' hi
  rcases List.mem_append.mp hr with hr | hr
  · have hr' : r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize), ProverAsm.Contract.Bus.jumpTableRegion ProverAsm.Contract.Bus.pushTermsJT ProverAsm.Contract.Bus.pushTermsArms,
        ProverAsm.Contract.Bus.jumpTableRegion ProverAsm.Contract.Bus.accumulateFormJT ProverAsm.Contract.Bus.accumulateFormArms] := List.mem_append_left _ hr
    exact not_both_of_apart (hro.2.2 r hr' _ hr0) (hro.2.1 r hr').1.1 (hro.1.1 _ hr0).1.1 hin hi'
  · have hv := h.call.vtables.1
    exact not_both_of_apart (hv.2.2 r hr _ List.mem_cons_self) (hv.2.1 r hr).1.1 (hv.1.1 _ List.mem_cons_self).1.1 hin hi'

end

section
variable [Host] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own rw rr bs : List (BitVec 64 × Nat)} {m m' : MachineData} {st : MachineState} {k i w ret δ : Nat} {ns : List Nat} {regs : List (Reg64 × Sym)}
  {words : List Write} {labels : List (Label × Nat)} {vregs : List (RegMm × List Sym)} {bounds : List (Sym × Nat)} {al : List (Sym × Nat × Int)} {vs : List (BitVec 64)} {code : List Directive} {R : MachineState → Prop}
  {lim : List (Nat × Nat × Nat)}

/-- A region that a walk only reads stays as at the entry, off the stack. -/
theorem RoR.seen {r : BitVec 64 × Nat} (h : RoR r) (hE : AtEntry c) (b : Body c σ' lines own δ m) : Seen c.S c.m0 64 m.dmem r := by
  rcases h with ⟨h1, h2⟩ | ⟨l, hl, rfl⟩
  · exact ro_seen hE b h1 h2 (args_ro hE)
  · exact ProverAsm.Whir.Open.got_seen hE.home (hE.argGot) b.call hl

/-- No held block has a byte of it. -/
theorem RoR.off_own {r W : BitVec 64 × Nat} (h : RoR r) (hE : AtEntry c) (b : Body c σ' lines own δ m) (hW : W ∈ own) {q : BitVec 64} (hq : InRange W.1 W.2 q) (hq' : InRange r.1 r.2 q) : False := by
  rcases h with ⟨h1, -⟩ | ⟨l, hl, rfl⟩
  · exact own_ro hE b hW hq ⟨r, h1, hq'⟩
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq'
    exact (got_at b.call).2.1 W (b.call.own.live W hW) l hl j hj hq

/-- **The environment is well formed.** -/
theorem tm_wf (hE : AtEntry c) (b : Body c σ' lines own 0 st.data) (hS : 2464 ≤ c.S) (hns : ns = (rw ++ rr).map (·.2)) (hwl : w = rw.length) (hl : (rw ++ rr).length ≤ 20)
    (hrw : ∀ r ∈ rw, OwnPart own r) (hpw : rw.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hrr : ∀ r ∈ rr, RoR r) :
    ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data).WFRo := by
  have H := hE.home
  have hrs := tm_regionsG (al := al) (i := i) (w := w) (ret := ret) (regs := regs) (words := words) (labels := labels) (vregs := vregs) (bounds := bounds) (m0 := c.m0) (vs := vs) hns hl
  have hseen : ∀ r ∈ rw ++ rr, Seen c.S c.m0 64 st.data.dmem r := fun r hr ↦ (List.mem_append.mp hr).elim (fun h ↦ ownPart_seen hE b (hrw r h)) fun h ↦ (hrr r h).seen hE b
  have hfa := fun r hr ↦ frameReg_apart H hE.args (F := 2456) hS (hseen r hr)
  have hcross : ∀ r ∈ rw, ∀ r' ∈ rr, Apart r.1 r.2 r'.1 r'.2 := fun r hr r' hr' ↦ by
    have h1 := hseen r (List.mem_append_left _ hr)
    have h2 := hseen r' (List.mem_append_right _ hr')
    exact Fragment.apart_of_disjoint h1.pos h2.pos h1.noWrap h2.noWrap fun q hq hq' ↦ by
      obtain ⟨W, hW, hin⟩ := ownPart_own b (hrw r hr) hq
      exact (hrr r' hr').off_own hE b hW hin hq'
  have get : ∀ {j : Nat} {x : BitVec 64 × Nat}, ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data).regions[j]? = some x →
      (j = 0 ∧ x = frameReg c.m0 2456 64) ∨ (0 < j ∧ (rw ++ rr)[j - 1]? = some x) := fun {j x} h ↦ by
    have h : (frameReg c.m0 2456 64 :: (rw ++ rr))[j]? = some x := hrs ▸ h
    cases j with
    | zero => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | succ j => exact .inr ⟨by omega, h⟩
  refine ⟨fun j x n h ↦ ?_, fun j x n h ↦ ?_, fun j j' x x' n n' hro hne h h' ↦ ?_⟩
  · rcases get h with ⟨-, e⟩ | ⟨-, h⟩
    · have := frameReg_wrap H hE.args (F := 2456) hS
      rw [← e] at this
      exact this
    · exact (hseen _ (List.mem_of_getElem? h)).noWrap
  · rcases get h with ⟨-, e⟩ | ⟨-, h⟩
    · have := frameReg_map H hE.args b.call (F := 2456) hS
      rw [← e] at this
      exact this
    · exact (hseen _ (List.mem_of_getElem? h)).map
  · rcases get h with ⟨h0, e⟩ | ⟨h0, h⟩
    · rcases get h' with ⟨h0', -⟩ | ⟨-, h'⟩
      · exact absurd (h0.trans h0'.symm) hne
      · have := hfa _ (List.mem_of_getElem? h')
        rw [← e] at this
        exact this
    · have hjw : j - 1 < rw.length := by
        by_contra hc
        refine hro (List.mem_map.mpr ⟨j - 1 - w, List.mem_range.mpr ?_, by omega⟩)
        have := (List.getElem?_eq_some_iff.mp h).1
        rw [hns, List.length_map]
        omega
      have hr := List.mem_of_getElem? (List.getElem?_append_left hjw ▸ h)
      rcases get h' with ⟨-, e⟩ | ⟨h0', h'⟩
      · have := hfa _ (List.mem_of_getElem? h)
        rw [← e] at this
        exact this.symm
      · by_cases hjw' : j' - 1 < rw.length
        · rw [List.getElem?_append_left hjw] at h
          rw [List.getElem?_append_left hjw'] at h'
          obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp h
          obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp h'
          have hp := List.pairwise_iff_getElem.mp hpw
          rcases Nat.lt_or_gt_of_ne (show j - 1 ≠ j' - 1 by omega) with hlt | hlt
          · have := hp _ _ l1 l2 hlt
            rw [e1, e2] at this
            exact this
          · have := hp _ _ l2 l1 hlt
            rw [e1, e2] at this
            exact this.symm
        · rw [List.getElem?_append_right (by omega)] at h'
          exact hcross _ hr _ (List.mem_of_getElem? h')

/-- **A walk from a template**, and what each of its leaves keeps. The regions that are only read are constants or the slots of the library's functions. -/
theorem tm_walkG (hE : AtEntry c) (b : Body c σ' lines own 0 st.data) (hS : 2464 ≤ c.S) (hp : Placed code k) (rw rr : List (BitVec 64 × Nat)) (vs : List (BitVec 64)) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts (tm i ns w regs words labels ret vregs bounds al).i (tm i ns w regs words labels ret vregs bounds al).S = some lv) (hpc : st.pc = Host.addrOf (k + i))
    (hns : ns = (rw ++ rr).map (·.2)) (hwl : w = rw.length) (hl : (rw ++ rr).length ≤ 20)
    (hrw : ∀ r ∈ rw, OwnPart own r) (hpw : rw.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hrr : ∀ r ∈ rr, RoR r)
    (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data))
    (hwords : ∀ x ∈ words, x.n = 8 ∧ WordAt st.data.dmem (((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data).base x.r + BitVec.ofNat 64 x.off) 8
      (x.v.eval ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data)).toNat)
    (hlab : ∀ p ∈ labels, ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ al, p.1.eval ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data) = ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ vregs, VecOk ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data) p.2 (st.data.zmms.get512 p.1))
    (hb : ∀ p ∈ bounds, (p.1.eval ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data) k) lv)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data) k st' → Reaches st st' →
      (∀ {o δ' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + δ' = 8 → writesWithin lf.S lim = true → limOk ns w lim = true → Kp c σ' lines own rw lim δ' st.data st'.data) →
        Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have H := hE.home
  have hwf := tm_wf (al := al) (k := k) (i := i) (ret := ret) (regs := regs) (words := words) (labels := labels) (vregs := vregs) (bounds := bounds) (vs := vs) hE b hS hns hwl hl hrw hpw hrr
  have hrs := tm_regionsG (al := al) (i := i) (w := w) (ret := ret) (regs := regs) (words := words) (labels := labels) (vregs := vregs) (bounds := bounds) (m0 := c.m0) (vs := vs) hns hl
  have hb0 : (((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data).regions)[0]? = some (frameReg c.m0 2456 64) := by
    show ((tm i ns w regs words labels ret vregs bounds al).regions (gh c.m0 (rw ++ rr) vs))[0]? = _
    rw [hrs]; rfl
  have hbase : ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 2464 := by
    show ((((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data).regions)[0]?.map (·.1)).getD 0 = _
    rw [hb0]; rfl
  refine walk_step hp hw hpc hwf (Cut2.match_of (fun p hp' ↦ ?_) (fun x hx j hj ↦ ?_) hlab hal hv hb) hret (.refl _)
    (allOf_of_forall fun lf hlf st' hl' hr' ↦ mem_of_allOf cont hlf st' hl' hr' fun {o δ'} lim hsp ho hwr hlim ↦ ?_)
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact (b.call.rsp.trans (body_rsp 2456)).trans (congrArg (· + BitVec.ofNat 64 8) hbase.symm)
    · exact hregs p hp'
  · obtain ⟨h1, h2⟩ := hwords x hx
    have := known_word h2 (i := j) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  · have hrsp : rspOf st'.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + δ') := by
      have h0 : rspOf st'.data = _ + BitVec.ofInt 64 (o : Int) := hl'.1.regs .rsp _ hsp
      have h1 := H.rsp
      rw [h0, hbase, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega), H.sub (by omega)]
      omega
    have hl2 := List.all_eq_true.mp hlim
    have hin : ∀ p ∈ lim, p.1 ≠ 0 → ∀ x n, (((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data).regions)[p.1]? = some (x, n) → p.2.2 ≤ n ∧ rw[p.1 - 1]? = some (x, n) := fun p hp' h0 x n hx ↦ by
      have h3 := hl2 p hp'
      rw [ite_eq_right h0, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h3
      have hx : (frameReg c.m0 2456 64 :: (rw ++ rr))[p.1]? = some (x, n) := hrs ▸ hx
      obtain ⟨j, hj⟩ : ∃ j, p.1 = j + 1 := ⟨p.1 - 1, by omega⟩
      rw [hj, List.getElem?_cons_succ] at hx
      rw [hj, Nat.add_sub_cancel] at h3 ⊢
      have h4 : ns.getD j 0 = n := by rw [hns, List.getD_eq_getElem?_getD, List.getElem?_map, hx]; rfl
      rw [h4] at h3
      exact ⟨h3.2, by rwa [List.getElem?_append_left (by omega)] at hx⟩
    have hcond : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ 2456) ∨ (p.1 ≠ 0 ∧ ∀ x n, (((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data).regions)[p.1]? = some (x, n) → p.2.2 ≤ n ∧
        ∀ q, InRange x n q → InRange (balancePs c.m0) proverStateBytes q ∨ InRegions own q) := fun p hp' ↦ by
      by_cases h0 : p.1 = 0
      · have h3 := hl2 p hp'
        rw [ite_eq_left h0, Nat.ble_eq] at h3
        exact .inl ⟨h0, h3⟩
      · refine .inr ⟨h0, fun x n hx ↦ ?_⟩
        obtain ⟨h3, h4⟩ := hin p hp' h0 x n hx
        exact ⟨h3, fun q hq ↦ .inr (ownPart_own b (hrw _ (List.mem_of_getElem? h4)) hq)⟩
    obtain ⟨k1, k2, k3⟩ := leaf_keep (A := 64) H hE.args b.call (by decide) hS (env := (tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data) rfl rfl hwf hb0 hl'.1 hrsp hwr hcond
    have off' : ∀ q, ¬ scratchRet c.m0 c.S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ r, rw[p.1 - 1]? = some r → ¬ InRange r.1 r.2 q) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hr ↦
      k3 q hq fun p hp' h0 x n hx hin' ↦ by
        obtain ⟨h3, h4⟩ := hin p hp' h0 x n hx
        exact hr p hp' h0 _ h4 ((inRange_iff (hwf.noWrap _ x n hx)).mpr ⟨by omega, by omega⟩)
    refine ⟨⟨k1, holeKept_trans b.hole fun q _ hn ↦ ?_⟩, k2, off'⟩
    by_cases hq : scratchRet c.m0 c.S q
    · exact absurd hn (not_none_of_some (b.call.stk_map H hq))
    · rw [off' q hq fun p hp' h0 r hr hin' ↦ ?_]
      · exact hn
      · obtain ⟨W, hW, hin'⟩ := ownPart_own b (hrw r (List.mem_of_getElem? hr)) hin'
        exact not_none_of_some (live_byte b.call.la (b.call.own.live W hW) hin').1 hn

/-- The same with constants alone. -/
theorem tm_walk (hE : AtEntry c) (b : Body c σ' lines own 0 st.data) (hS : 2464 ≤ c.S) (hp : Placed code k) (rw rr : List (BitVec 64 × Nat)) (vs : List (BitVec 64)) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts (tm i ns w regs words labels ret vregs bounds).i (tm i ns w regs words labels ret vregs bounds).S = some lv) (hpc : st.pc = Host.addrOf (k + i))
    (hns : ns = (rw ++ rr).map (·.2)) (hwl : w = rw.length) (hl : (rw ++ rr).length ≤ 20)
    (hrw : ∀ r ∈ rw, OwnPart own r) (hpw : rw.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hrr : ∀ r ∈ rr, r ∈ roRs ∧ 0 < r.2)
    (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval ((tm i ns w regs words labels ret vregs bounds).envAt k (gh c.m0 (rw ++ rr) vs) st.data))
    (hwords : ∀ x ∈ words, x.n = 8 ∧ WordAt st.data.dmem (((tm i ns w regs words labels ret vregs bounds).envAt k (gh c.m0 (rw ++ rr) vs) st.data).base x.r + BitVec.ofNat 64 x.off) 8
      (x.v.eval ((tm i ns w regs words labels ret vregs bounds).envAt k (gh c.m0 (rw ++ rr) vs) st.data)).toNat)
    (hlab : ∀ p ∈ labels, ((tm i ns w regs words labels ret vregs bounds).envAt k (gh c.m0 (rw ++ rr) vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hv : ∀ p ∈ vregs, VecOk ((tm i ns w regs words labels ret vregs bounds).envAt k (gh c.m0 (rw ++ rr) vs) st.data) p.2 (st.data.zmms.get512 p.1))
    (hb : ∀ p ∈ bounds, (p.1.eval ((tm i ns w regs words labels ret vregs bounds).envAt k (gh c.m0 (rw ++ rr) vs) st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk ((tm i ns w regs words labels ret vregs bounds).envAt k (gh c.m0 (rw ++ rr) vs) st.data) k) lv)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds ((tm i ns w regs words labels ret vregs bounds).envAt k (gh c.m0 (rw ++ rr) vs) st.data) k st' → Reaches st st' →
      (∀ {o δ' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + δ' = 8 → writesWithin lf.S lim = true → limOk ns w lim = true → Kp c σ' lines own rw lim δ' st.data st'.data) →
        Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  tm_walkG hE b hS hp rw rr vs hw hpc hns hwl hl hrw hpw (fun r h ↦ .inl (hrr r h)) hregs hwords hlab (fun _ h ↦ absurd h List.not_mem_nil) hv hb hret cont

/-- **What stays at a leaf**: the frame, and the blocks `bs` that the walk does not write. -/
theorem Kp.stay {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {δ0 : Nat} (h : Kp c σ' lines own rw lim δ m m') (hE : AtEntry c) (b : Body c σ1 l1 own1 δ0 m) (hb : ∀ x ∈ bs, x = psRegion c ∨ x ∈ own1)
    (hd : ∀ p ∈ lim, p.1 ≠ 0 → ∀ r, rw[p.1 - 1]? = some r → ∀ x ∈ bs, ∀ q, InRange x.1 x.2 q → ¬ InRange r.1 r.2 q) {L : List (Nat × Nat)}
    (hL : ((frOf lim).all fun r ↦ Nat.ble r.2 r.1 || L.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : Stay c L bs m m' :=
  ⟨h.fr.mono hL, fun x hx q hq ↦ h.off q (mine_stk hE b hb hx hq) fun p hp h0 r hr ↦ hd p hp h0 r hr x hx q hq⟩

/-- The same where the walk writes the frame only. -/
theorem Kp.stay0 {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {δ0 : Nat} (h : Kp c σ' lines own rw lim δ m m') (hE : AtEntry c) (b : Body c σ1 l1 own1 δ0 m) (hb : ∀ x ∈ bs, x = psRegion c ∨ x ∈ own1)
    (h0 : (lim.all fun p ↦ p.1 == 0) = true) {L : List (Nat × Nat)} (hL : ((frOf lim).all fun r ↦ Nat.ble r.2 r.1 || L.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : Stay c L bs m m' :=
  h.stay hE b hb (fun p hp h1 ↦ absurd (beq_iff_eq.mp (List.all_eq_true.mp h0 p hp)) h1) hL

end

/-! ## Regions' values -/

section
variable {m0 : MachineData}

/-- The frame's word `o(%rsp)` in a template. -/
theorem fw_in {o v : Nat} {x : BitVec 64} {dm : DataMem} (h : WordAt dm (bf m0 o) 8 v) (hx : x.toNat = v) : WordAt dm (rspOf m0 - BitVec.ofNat 64 2464 + BitVec.ofNat 64 (o + 8)) 8 x.toNat := word_in (F := 2456) (n := 64) h hx

end

#guard_axioms tm_walk
#guard_axioms Kp.stay

end

end ProverAsm.Bus.X64.Balance.Serial
