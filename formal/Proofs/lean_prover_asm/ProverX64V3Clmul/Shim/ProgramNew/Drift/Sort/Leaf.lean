module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Short

/-!
# `drift::sort`: leaves into the run detection's cuts

The facts at the scans (`PScan`), the run found (`PRn`) and the reverse (`PRv`); a leaf into a cut
with no window (`leaf0`), with one (`leaf1`), into the reverse (`leafRv`); the slice across a leaf
that writes only the frame (`v_frame`); the arithmetic of the conditions and the addresses.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart)

set_option Elab.async false

@[expose] public section

theorem frameCut_a0 : FrameCut a0 := ⟨rfl, fun q hq => by simpa [a0, scanH, mcut] using hq⟩
theorem frameCut_d0 : FrameCut d0 := ⟨rfl, fun q hq => by simpa [d0, scanH, mcut] using hq⟩
theorem frameCut_rn : FrameCut rn := ⟨rfl, fun q hq => by simpa [rn, mcut] using hq⟩
theorem frameCut_rv : FrameCut rv := ⟨rfl, fun q hq => by simpa [rv, mcut] using hq⟩

/-- **The facts at a scan** (`a0`, `d0`) of the rest `R` from its first entries: the scan's index `i`
(ghost 35) from `2` and below `|R|`, the key of entry `i` (38) at its byte `24`. -/
def PScan (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ ∃ W R rs ds, Loop m0 xs eager W R rs ds (g 25).toNat d.dmem ∧
    (g 23).toNat = W.length ∧ (g 24).toNat = R.length ∧ (g 26).toNat = rs.length ∧
    g 28 = reg m0 .rdi + BitVec.ofNat 64 (32 * W.length) ∧ 2 ≤ (g 35).toNat ∧ (g 35).toNat < R.length ∧
    g 38 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + (g 35).toNat) + 24)

/-- **The facts at `rn`**, the run found: its length (ghost 35) from `2` to `|R|`. -/
def PRn (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ ∃ W R rs ds, Loop m0 xs eager W R rs ds (g 25).toNat d.dmem ∧
    (g 23).toNat = W.length ∧ (g 24).toNat = R.length ∧ (g 26).toNat = rs.length ∧
    g 28 = reg m0 .rdi + BitVec.ofNat 64 (32 * W.length) ∧ 2 ≤ (g 35).toNat ∧ (g 35).toNat ≤ R.length

/-- **The facts at `rv`**, the reverse of the run of `i` entries (ghost 35) after `j` swaps: the
front (40) at entry `j`, the back (41) at entry `i - 1 - j`, `i / 2 - j` swaps left (42), one or
more. -/
def PRv (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ ∃ W R rs ds j, Loop m0 xs eager W R rs ds (g 25).toNat d.dmem ∧
    (g 23).toNat = W.length ∧ (g 26).toNat = rs.length ∧ 2 ≤ (g 35).toNat ∧ (g 35).toNat ≤ R.length ∧
    1 ≤ (g 42).toNat ∧ j + (g 42).toNat = (g 35).toNat / 2 ∧
    g 40 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + j)) ∧
    g 41 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + ((g 35).toNat - 1 - j)))

/-! ## The arithmetic -/

section
variable [Kraken.Labels] {E : Env}

theorem cmpEq {a b : Sym} {x y : Nat} (ha : (a.eval E).toNat = x) (hb : (b.eval E).toNat = y) :
    (SBool.cmp .eq .W64 a b).eval E = decide (x = y) := by
  rw [ev_eq, ← ha, ← hb]
  exact decide_eq_decide.mpr BitVec.toNat_inj.symm

theorem add1_toNat {a : Sym} {i : Nat} (h : (a.eval E).toNat = i) (hi : i + 1 < 2 ^ 64) :
    ((add64 a (.lit 1)).eval E).toNat = i + 1 := by
  show (BinOp.apply .add .W64 (a.eval E) (BitVec.ofNat 64 1)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, h]
  omega

theorem sub1_toNat {a : Sym} {i : Nat} (h : (a.eval E).toNat = i) (hi : 1 ≤ i) :
    ((Sym.bin .sub .W64 a (.lit 1)).eval E).toNat = i - 1 := by
  show (BinOp.apply .sub .W64 (a.eval E) (BitVec.ofNat 64 1)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h]

theorem shr1_toNat {a : Sym} {i : Nat} (h : (a.eval E).toNat = i) : ((shr1 a).eval E).toNat = i / 2 := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 1) = 1 := by decide
  show (BinOp.apply .shr .W64 (a.eval E) (BitVec.ofNat 64 1)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  rw [show (a.eval E).ushiftRight 1 = a.eval E >>> 1 from rfl, BitVec.toNat_ushiftRight, h,
    Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem shl5_eval {a : Sym} {i : Nat} (h : (a.eval E).toNat = i) (hi : i ≤ 2 ^ 20) :
    (shl5 a).eval E = BitVec.ofNat 64 (32 * i) :=
  ofNat_of_toNat (by rw [← h]; exact shl5_toNat (by omega))

end

/-- A constant added to an address. -/
theorem addr_c {v : BitVec 64} {a b c : Nat} (h : a + c = b) :
    BitVec.ofNat 64 c + (v + BitVec.ofNat 64 a) = v + BitVec.ofNat 64 b := by
  rw [← h, BitVec.ofNat_add]; ring

/-- `-32` added to an address. -/
theorem addr_m32 {v : BitVec 64} {a b : Nat} (h : a + 32 = b) :
    BitVec.ofNat 64 18446744073709551584 + (v + BitVec.ofNat 64 b) = v + BitVec.ofNat 64 a := by
  rw [← h, BitVec.ofNat_add, show BitVec.ofNat 64 18446744073709551584 = -BitVec.ofNat 64 32 by decide]
  ring

/-! ## The leaves -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **The slice across a leaf that writes only the frame.** -/
theorem v_frame (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) A P g st) (hc : FrameCut A)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, F)] = true)
    {ys : List Ent} (hl : ys.length = xs.length) (hv : ElemsAt EntAt 32 st.data.dmem (reg m0 .rdi) ys) :
    ElemsAt EntAt 32 st'.data.dmem (reg m0 .rdi) ys := by
  have hn := hb.2.2.1
  have hnw := hb.v_end
  refine ElemsAt.of_eq entAt_local hv fun i hi => hm.sameOutside_within hA.wf hw _ fun h =>
    (Kit.VS.ok (F := F) hb (.inl ?_)).2.1 (Kit.dirty_frame hA hc h |>.ok hb hS).1
  rw [inRange_iff (by rw [hn]; omega), toNat_add_ofNat _ _ (by omega), hn]
  omega

/-- **A leaf into a cut with no window.** -/
theorem leaf0 (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A)
    (hcB : FrameCut B) (hrs : B.rs = rs0) (hro : B.ro = [1]) (hbn : B.born = []) (hal : B.aliases = [])
    (hbd : B.bounds = []) (hdB : (0, 0, F) ∈ B.dirty)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' A B p Sy (writable A) = true)
    (e17 : gOf σ' (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 F)
    (e18 : gOf σ' (A.envAt k g st.data) 18 = gotAddr "memcpy")
    (hQ : Q' (gOf σ' (A.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') (gOf σ' (A.envAt k g st.data)) s := by
  obtain ⟨hreg, hba⟩ := rs0_regsOk hb hrs hro hbn e17 e18
  exact Kit.next_at hb hS hA hcA hcB hdB hm hpc hok hreg hba (fun q hq => by rw [hal] at hq; cases hq)
    (fun q hq => by rw [hbd] at hq; cases hq) hQ

/-- **A leaf into a cut with no window**, its bounds checked. -/
theorem leaf0b (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A)
    (hcB : FrameCut B) (hrs : B.rs = rs0) (hro : B.ro = [1]) (hbn : B.born = []) (hal : B.aliases = [])
    (hdB : (0, 0, F) ∈ B.dirty)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' A B p Sy (writable A) = true)
    (e17 : gOf σ' (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 F)
    (e18 : gOf σ' (A.envAt k g st.data) 18 = gotAddr "memcpy")
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) s.data)).toNat < q.2)
    (hQ : Q' (gOf σ' (A.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') (gOf σ' (A.envAt k g st.data)) s := by
  obtain ⟨hreg, hba⟩ := rs0_regsOk hb hrs hro hbn e17 e18
  exact Kit.next_at hb hS hA hcA hcB hdB hm hpc hok hreg hba (fun q hq => by rw [hal] at hq; cases hq) hbd hQ

/-- **A leaf into a cut with one window** (region 2, ghost `j`, `n` bytes): `n` bytes of the slice
from its byte `o`. -/
theorem leaf1 (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A)
    (hcB : FrameCut B) {j n : Nat} (hrs : B.rs = rs0 ++ [(j, n)]) (hro : B.ro = [1]) (hbn : B.born = [2])
    (hal : B.aliases = [(.var j, 2, 0)]) (hbd : B.bounds = []) (hdB : (0, 0, F) ∈ B.dirty)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' A B p Sy (writable A) = true)
    (e17 : gOf σ' (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 F)
    (e18 : gOf σ' (A.envAt k g st.data) 18 = gotAddr "memcpy") {o : Nat}
    (ej : gOf σ' (A.envAt k g st.data) j = reg m0 .rdi + BitVec.ofNat 64 o) (hn : 0 < n)
    (hle : o + n ≤ 32 * xs.length) (hQ : Q' (gOf σ' (A.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') (gOf σ' (A.envAt k g st.data)) s := by
  set g' := gOf σ' (A.envAt k g st.data)
  have hreg : RegsOk F σ S m0 B g' := fun r b n' hbr => by
    rw [Cut.regions_get, hrs] at hbr
    match r, hbr with
    | 0, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e17]; exact Kit.frame_regionOk (by rw [hro]; decide) (by rw [hbn]; decide)
    | 1, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e18]; exact Kit.got_ok hb (by rw [hro]; decide) (by rw [hbn]; decide)
    | 2, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [ej]; exact Kit.vwin_regionOk hb (by rw [hro]; decide) (by rw [hbn]; decide) hn hle
    | r + 3, hbr => cases hbr
  refine Kit.next_at hb hS hA hcA hcB hdB hm hpc hok hreg
    (fun r r2 _ _ _ _ hne hr hr2 => by rw [hbn, List.mem_singleton] at hr hr2; omega) (fun q hq => ?_)
    (fun q hq => by rw [hbd] at hq; cases hq) hQ
  rw [hal, List.mem_singleton] at hq
  subst hq
  show g' j = (B.envAt k g' s.data).base 2 + BitVec.ofInt 64 0
  rw [Kit.base_of (B := B) (r := 2) (j := j) (n := n) (by rw [hrs]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]

/-- **A leaf into the reverse**: its front at the slice's byte `o1`, its back at `o2`, apart. -/
theorem leafRv (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + rv.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' A rv p Sy (writable A) = true)
    (e17 : gOf σ' (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 F)
    (e18 : gOf σ' (A.envAt k g st.data) 18 = gotAddr "memcpy") {o1 o2 : Nat}
    (e40 : gOf σ' (A.envAt k g st.data) 40 = reg m0 .rdi + BitVec.ofNat 64 o1)
    (e41 : gOf σ' (A.envAt k g st.data) 41 = reg m0 .rdi + BitVec.ofNat 64 o2)
    (h1 : o1 + 32 ≤ 32 * xs.length) (h2 : o2 + 32 ≤ 32 * xs.length) (hap : o1 + 32 ≤ o2 ∨ o2 + 32 ≤ o1)
    (hQ : PRv m0 xs eager (gOf σ' (A.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) rv (Pq rt σ S m0 rv (PRv m0 xs eager)) (gOf σ' (A.envAt k g st.data)) s := by
  set g' := gOf σ' (A.envAt k g st.data)
  have hnw := hb.v_end
  have hrs : rv.rs = rs0 ++ [(40, 32), (41, 32)] := rfl
  have hbn : rv.born = [2, 3] := rfl
  have hro : rv.ro = [1] := rfl
  have reg2 : (rv.regions g')[2]? = some (g' 40, 32) := by rw [Cut.regions_get, hrs]; rfl
  have reg3 : (rv.regions g')[3]? = some (g' 41, 32) := by rw [Cut.regions_get, hrs]; rfl
  have hreg : RegsOk F σ S m0 rv g' := fun r b n' hbr => by
    rw [Cut.regions_get, hrs] at hbr
    match r, hbr with
    | 0, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e17]; exact Kit.frame_regionOk (by rw [hro]; decide) (by rw [hbn]; decide)
    | 1, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e18]; exact Kit.got_ok hb (by rw [hro]; decide) (by rw [hbn]; decide)
    | 2, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e40]; exact Kit.vwin_regionOk hb (by rw [hro]; decide) (by rw [hbn]; decide) (by decide) h1
    | 3, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e41]; exact Kit.vwin_regionOk hb (by rw [hro]; decide) (by rw [hbn]; decide) (by decide) h2
    | r + 4, hbr => cases hbr
  have hba : BornApart rv g' := fun r r2 b b2 n n2 hne hr hr2 hbr hbr2 => by
    rw [hbn] at hr hr2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    unfold Apart
    rcases hr with rfl | rfl <;> rcases hr2 with rfl | rfl
    · exact absurd rfl hne
    · rw [reg2] at hbr; rw [reg3] at hbr2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr2)
      rw [e40, e41, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · rw [reg3] at hbr; rw [reg2] at hbr2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr2)
      rw [e40, e41, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · exact absurd rfl hne
  refine Kit.next_at hb hS hA hcA frameCut_rv (by decide) hm hpc hok hreg hba (fun q hq => ?_)
    (fun q hq => by cases hq) hQ
  have hal : rv.aliases = [(.var 40, 2, 0), (.var 41, 3, 0)] := rfl
  rw [hal] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show g' 40 = (rv.envAt k g' s.data).base 2 + BitVec.ofInt 64 0
    rw [Kit.base_of (B := rv) (r := 2) (j := 40) (n := 32) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  · show g' 41 = (rv.envAt k g' s.data).base 3 + BitVec.ofInt 64 0
    rw [Kit.base_of (B := rv) (r := 3) (j := 41) (n := 32) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
