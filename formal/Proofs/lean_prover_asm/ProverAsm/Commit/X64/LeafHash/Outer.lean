module

public import ProverAsm.Commit.X64.LeafHash.Loop
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.LeafHash.Basic
public meta import ProverAsm.Commit.X64.LeafHash.Loop
public meta import Bridge.ProverX64V3Clmul.Code.Commit.LeafHasherHash

/-!
# `LeafHasher::hash`: a tile's digests, the outer loop and the `Staged` arm

`stepC`: from `cutC` (the tile's slots filled) the call of `hash_many_from_state_uninit` on the tile
writes the digests of the tile's rows after those of the tiles before (`hashMany_tile`,
`leafDigests_add`); the panic of a tile above `STAGE_TILE_BYTES` is ruled out. `stepH`: on to the
next tile, or the return after the last. `outer`: the loop by induction on the tiles left. `staged`:
the arm from the entry's first `div`.

Every step lemma is stated under a step relation the run goes under (`Run`): `leaf_hash_run`.
`leaf_hash_specIn` is the confined contract (`LeafHashSpecIn`) from `hash_many_from_state_uninit`'s
(`HashManySpecIn`), `leaf_hash_correct` the contract from the callees' (`LeafHashCallees`).
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Commit.LeafHasherHash (code)

set_option Elab.async false

sym_walk wC := run code (jumpTable code) panics cutC.i cutC.S
sym_walk wH := run code (jumpTable code) (152 :: panics) cutH.i cutH.S

public section

theorem okCH : callOk2 [] [] [] cutC cutH 4 wC.S1 wLim [] [] = true := by decide +kernel
theorem okCHw : writesWithin wC.S1 wLim = true := by decide +kernel
theorem okHL : edgeOk2 σHL cutH cutL 4 wH.S0 wLim = true := by decide +kernel
theorem okHret : exitOk fsz cutH.toCut wH.S1 (.var 16) [(0, 0, fsz)] = true := by decide +kernel

end

@[expose] public section

end

public section

/-- A tile's digests end within the digests. -/
theorem nr_end {a n p : Nat} (h : a ≤ n) : a + min (n - a) p ≤ n := by
  have := Nat.min_le_left (n - a) p
  omega

theorem shl5_ofNat {a : Nat} (h : 32 * a < 2 ^ 64) :
    BitVec.ofNat 64 a <<< 5 = BitVec.ofNat 64 (32 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  omega

section
variable [Host] {k : Nat} {c : Call} {tr : MachineState → (MachineState → Prop) → Prop}

/-- Region 1 of a cut of the `Staged` arm: the hasher. -/
theorem region1 {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hrs : A.rs = entry.rs) :
    (A.envAt k g d).regions[1]? = some (g Reg64.rdi.idx, 224) := by
  show (A.regions g)[1]? = _
  rw [Cut.regions_get, hrs]
  rfl

/-- A byte of the stack below the entry RSP: below the frame (outer memory) or in it. -/
theorem Pre.stack_split (hpre : Pre c) {p : BitVec 64} (h : InRange (stackOf c.m0 c.n) c.n p) :
    InRange (stackOf c.m0 c.n) (c.n - fsz) p ∨ c.frame p := by
  obtain ⟨hbN, htN, hstN, hSn, hnR, hR8⟩ := hpre.nums
  have hfs : fsz = 16640 := rfl
  have := InRange.toNat (by unfold NoWrap; rw [hstN]; omega) h
  rw [hstN] at this
  by_cases h1 : p.toNat < (rspOf c.m0).toNat - fsz
  · exact .inl (inRange_of_toNat (by rw [hstN]; omega) (by rw [hstN]; omega))
  · exact .inr (inRange_of_toNat (by rw [hbN]; omega) (by rw [hbN]; omega))

/-- Memory off the frame and the outer memory is the entry's. -/
theorem Pre.same_of_fr (hpre : Pre c) {d : MachineData} (hFr : c.Fr d) {p : BitVec 64}
    (h1 : ¬c.frame p) (h2 : ¬c.Out p) : d.dmem.get? p = c.m0.dmem.get? p :=
  hFr p fun h => h.elim (fun h => h2 (.inr h)) fun h =>
    (hpre.stack_split h).elim (fun h => h2 (.inl h)) h1

/-- The digests' bytes of tile `t`. -/
theorem Pre.out_toNat (hpre : Pre c) {a l : Nat} (h : a + l ≤ 32 * c.count) (hl : 0 < l) :
    (c.out + BitVec.ofNat 64 a).toNat = c.out.toNat + a ∧ c.out.toNat + 32 * c.count ≤ 2 ^ 64 ∧
      (c.out.toNat + 32 * c.count ≤ (rspOf c.m0).toNat - c.n ∨
        (rspOf c.m0).toNat + 8 ≤ c.out.toNat) := by
  obtain ⟨-, -, hstN, -, hn, -⟩ := hpre.nums
  have hnw := hpre.bufOut.2.1
  have hap := hpre.bufOut.2.2
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [hstN] at hap
  refine ⟨toNat_add_ofNat _ _ (by omega), hnw, by omega⟩

/-- **At the call of `hash_many_from_state_uninit` on tile `t`**: its entry, where it returns, its arguments and its precondition. -/
@[expose] def TileCall (rt : Runtime) (k : Nat) (c : Call) (t : Nat) (st : MachineState) : Prop :=
  st.pc = Kraken.label! hashManySym ∧ retOf st.data = Host.addrOf (k + cutH.i) ∧ HashManyPre rt c.S st.data ∧
    reg st.data .rdi = rspOf st.data + 208#64 ∧ reg st.data .rcx = c.h + BitVec.ofNat 64 24 ∧
    reg st.data .r8 = c.out + BitVec.ofNat 64 (32 * (t * c.pt)) ∧ (reg st.data .r9).toNat = 32 * c.nr t ∧ 0 < c.nr t ∧ c.nr t ≤ c.count

/-- **The tile's slots filled, the run reaches its call of `hash_many_from_state_uninit`** (`TileCall`); from there, with the callee's contract, the
digests of the tile's rows. -/
theorem stepC_call {rt : Runtime} (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : RunLib rt c tr) {t : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH cutC (PF c t) g st) :
    Eventually tr (fun st1 => TileCall rt k c t st1 ∧ (Run rt c tr →
      Eventually tr (fun st' => ∃ g', At2 k c.m0 fsz c.Out NoH cutH (PH c t) g' st') st1)) st := by
  obtain ⟨hx, hmem⟩ := hA.p
  have hgl := hx.2.1
  have ht := hx.1
  have h17 := base17 hA
  have hb0 := region0 (A := cutC) (k := k) (d := st.data) rfl h17
  obtain ⟨hbN, htN, hstN, hSn, hnR, hR8⟩ := hpre.nums
  have hfs : fsz = 16640 := rfl
  have hnr : c.nr t ≤ c.pt := c.nr_le
  have hnr1 := hs.nr_pos ht
  have hpt := c.pt_le
  have hptl := c.perTile_le
  have hpm : c.pt * c.img ≤ 16384 := Stg.pt_mul
  have hnm : c.nr t * c.img ≤ 16384 := Nat.le_trans (Nat.mul_le_mul_right _ hnr) hpm
  have hlc := hs.lt_count ht
  have hend : t * c.pt + c.nr t ≤ c.count := nr_end (Nat.le_of_lt hlc)
  have hcnt := hs.outLt
  have hdone := Nat.le_of_lt hlc
  have h58 : g 58 = BitVec.ofNat 64 (c.nr t) := hx.2.2.1
  refine At2.walkR hr.lift hp hA (hpre.cut_in hA rfl rfl rfl) wC (by simp [AllOf, Stop.RetOk] <;> rfl)
    ⟨fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩ <;>
    obtain ⟨hm, hc, hpc⟩ := hl <;> simp only [CondsOk, AllOf] at hc
  · -- A tile above `STAGE_TILE_BYTES`: ruled out.
    exfalso
    have h := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, envAt_vars, h58,
      hgl.img, mul_ofNat, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
      show Width.W64.bits = 64 from rfl] at h
    rw [Nat.mod_eq_of_lt (show c.nr t * c.img < 2 ^ 64 by omega)] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  -- The call.
  have hsameW := hm.sameOutside_within hA.wf okCHw
  have hmem1 : Mem c st1.data (t * c.pt) t (c.nr t) :=
    hmem.keep hpre hb0 hdone (by omega) hm.df hsameW
  have hFr1 := hmem1.fr
  have hk0 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hsame : ∀ p, ¬c.frame p → ¬c.Out p → st1.data.dmem.get? p = c.m0.dmem.get? p :=
    fun p h1 h2 => hpre.same_of_fr hFr1 h1 h2
  have hb1 : (cutC.envAt k g st.data).base 1 = c.h :=
    (Env.base_eq (region1 rfl)).trans (hA.fixed.regs .rdi)
  have hrsp : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (cutC.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi : reg st1.data .rdi = c.tile := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 208) rfl]
    show (cutC.envAt k g st.data).base 0 + BitVec.ofInt 64 208 = _
    rw [Env.base_eq hb0]
    rfl
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 (c.nr t * c.img) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.bin .mul .W64 (.var 58) (.var 48)) rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, h58, hgl.img, mul_ofNat]
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 c.img := (hm.regs .rdx (.var 48) rfl).trans hgl.img
  have hrcx : reg st1.data .rcx = c.h + BitVec.ofNat 64 24 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx (.ptr 1 24) rfl]
    show (cutC.envAt k g st.data).base 1 + BitVec.ofInt 64 24 = _
    rw [hb1]
    rfl
  have hr8 : reg st1.data .r8 = c.out + BitVec.ofNat 64 (32 * (t * c.pt)) := by
    rw [show reg st1.data .r8 = _ from hm.regs .r8 (.bin .add .W64 (.var 2)
      (.bin .shl .W64 (.bin .mul .W64 (.var 53) (.var 50)) (.lit 5))) rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hgl.tt, hgl.pt, mul_ofNat,
      shiftCount_lit .W64 5 (by decide)]
    rw [shl5_ofNat (by omega), show g 2 = reg c.m0 .rcx from hA.fixed.regs .rcx]
  have hr9 : reg st1.data .r9 = BitVec.ofNat 64 (32 * c.nr t) := by
    rw [show reg st1.data .r9 = _ from hm.regs .r9 (.bin .shl .W64 (.var 62) (.lit 5)) rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hx.2.2.2,
      shiftCount_lit .W64 5 (by decide)]
    rw [shl5_ofNat (by omega)]
  have hr9N : (reg st1.data .r9).toNat = 32 * c.nr t := by
    rw [hr9, BitVec.toNat_ofNat]; omega
  have hrsiN : (reg st1.data .rsi).toNat = c.nr t * c.img := by
    rw [hrsi, BitVec.toNat_ofNat]; omega
  have himgN : (reg st1.data .rdx).toNat = c.img := by
    rw [hrdx, BitVec.toNat_ofNat]; have := hs.imgLe; omega
  obtain ⟨hoN, honw, hoap⟩ := hpre.out_toNat (a := 32 * (t * c.pt)) (l := 32 * c.nr t) (by omega) (by omega)
  have cs := hpre.callee_base hrsp
  have c1 := hpre.callee_le
  have hmx : hashManyStack c.S ≤ max (hashManyStack c.S) c.S := Nat.le_max_left _ _
  have hbufO : BufAt c.m0 c.n (c.out + BitVec.ofNat 64 (32 * (t * c.pt))) (32 * c.nr t) :=
    hpre.bufAt_sub hpre.bufOut (by omega) (by omega)
  have hbufS := hpre.bufAt_sub hpre.bufH (o := 24) (len' := 200) (by omega) (by omega)
  have hhN := hpre.bufH.2.1
  unfold NoWrap at hhN
  have hhap := hpre.apOH
  unfold Apart at hhap
  have hh24 : (c.h + BitVec.ofNat 64 24).toNat = c.h.toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hWr1 : ∀ q, ProverAsm.Keccak.X64.hashManyWr c.S st1.data q → c.Wr q := fun q h =>
    h.elim (hpre.callee_wr hrsp hpre.callee_le) fun h => by
      rw [hr8, hr9N] at h
      exact wr_of_out h (by rw [hoN]; omega) (by rw [hoN]; omega)
  -- The callee's precondition.
  have hpre1 : HashManyPre rt c.S st1.data := by
    refine ⟨hr.rule_at (ProverAsm.Runtime.CallRule.sub hpre.df hrsp (by decide) (hm.df.trans hmem.df))
        hFr1.wr hWr1, callee_stackOk hpre.stack hpre.callee_le hrsp hk0,
      hpre.tablesAt_callee hk0 hsame hrsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (reg st1.data .r9).toNat % 32 = 0
      rw [hr9N]; omega
    · show (reg st1.data .r9).toNat < 2 ^ 63
      rw [hr9N]; omega
    · show (reg st1.data .rsi).toNat = (reg st1.data .r9).toNat / 32 * (reg st1.data .rdx).toNat
      rw [hrsiN, hr9N, himgN, Nat.mul_div_cancel_left _ (by decide)]
    · show BufAt st1.data _ (reg st1.data .rdi) (reg st1.data .rsi).toNat
      rw [hrdi, hrsiN]
      refine ⟨fun i hi => ?_, by unfold NoWrap; omega, ?_⟩
      · have := toNat_add_ofNat c.tile i (by omega)
        exact hk0 _ (hpre.stack_mapped (by rw [this]; omega) (by rw [this]; omega))
      · unfold Apart; rw [cs]; omega
    · show BufAt st1.data _ (reg st1.data .rcx) 200
      rw [hrcx]
      exact hpre.bufAt_callee hk0 hrsp hbufS
    · show BufAt st1.data _ (reg st1.data .r8) (reg st1.data .r9).toNat
      rw [hr8, hr9N]
      exact hpre.bufAt_callee hk0 hrsp hbufO
    · show Apart (reg st1.data .r8) (reg st1.data .r9).toNat (reg st1.data .rdi) (reg st1.data .rsi).toNat
      rw [hr8, hr9N, hrdi, hrsiN]
      unfold Apart; rw [hoN]; omega
    · show Apart (reg st1.data .r8) (reg st1.data .r9).toNat (reg st1.data .rcx) 200
      rw [hr8, hr9N, hrcx]
      unfold Apart; rw [hoN, hh24]; omega
    · show ApartTables (reg st1.data .r8) (reg st1.data .r9).toNat hashManyTables
      rw [hr8, hr9N]
      intro tb htb
      have := hpre.apOT tb htb
      unfold Apart at this ⊢
      rw [hoN]; omega
    · show GotAt st1.data _ [(reg st1.data .r8, (reg st1.data .r9).toNat)] ["memcpy"]
      rw [hr8, hr9N]
      refine hpre.gotAt_callee hsame hrsp fun l hl => ?_
      have := (hpre.slot hl).2.2.2
      unfold Apart at this ⊢
      rw [hoN]; omega
  refine .done _ ⟨⟨hpc.1, hpc.2, hpre1, by rw [hrdi, hrsp], hrcx, hr8, hr9N, hnr1, by omega⟩, fun hr => ?_⟩
  -- The callee's accesses: its stack, the tile's digests, the tile, the state, the tables, its GOT
  -- slot.
  have hRd1 : ∀ q, ProverAsm.Keccak.X64.hashManyRd c.S st1.data q → c.Rd q := fun q h => by
    rcases h with h | h | h | h | h
    · exact .inl (hWr1 q h)
    · rw [hrdi, hrsiN] at h
      exact .inl (hpre.wr_of_frame h (by rw [htN]; omega) (by rw [htN]; omega))
    · have hc24 : (reg st1.data .rcx).toNat = c.h.toNat + 24 := by rw [hrcx]; exact hh24
      exact rd_of_hasher h (by omega) (by omega)
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inr h))))
  -- The callee's footprint: the tile's digests and its stack, outer memory.
  have hrc : ∀ a, (InRange (c.out + BitVec.ofNat 64 (32 * (t * c.pt))) (32 * c.nr t) a ∨
      InRange (stackOf st1.data (hashManyStack c.S)) (hashManyStack c.S) a) → c.Out a :=
    fun a h => h.elim (fun h => .inr (inRange_sub h (by rw [hoN]; omega) (by rw [hoN]; omega)))
      fun h => .inl (inRange_sub h (by rw [cs, hstN]; omega) (by rw [cs, hstN]; omega))
  refine Eventually.monoR (At2.callR hA hm hpc hr.hm ⟨hpre1, hRd1, hWr1⟩ rfl (B := cutH) (H' := NoH)
    (P' := PH c t)
    (σ := []) (res := []) (resM := []) (p := 4) (lim := wLim) (clim := []) (cp := [])
    (Rc := fun a => InRange (c.out + BitVec.ofNat 64 (32 * (t * c.pt))) (32 * c.nr t) a ∨
      InRange (stackOf st1.data (hashManyStack c.S)) (hashManyStack c.S) a) okCH fun st2 hq => ?_)
    fun st2 h => ⟨_, h⟩
  obtain ⟨hbytes, ⟨hso, hsv⟩, hdf2⟩ := hq
  have hso' : SameOutside st1.data.dmem st2.data.dmem fun a =>
      InRange (c.out + BitVec.ofNat 64 (32 * (t * c.pt))) (32 * c.nr t) a ∨
        InRange (stackOf st1.data (hashManyStack c.S)) (hashManyStack c.S) a := by
    have h := hso
    simp only [hr8, hr9N] at h
    exact h
  -- A byte off the tile's digests and the callee's stack is as before the call.
  have keep : ∀ a, ¬(c.out.toNat + 32 * (t * c.pt) ≤ a.toNat ∧
      a.toNat < c.out.toNat + 32 * (t * c.pt) + 32 * c.nr t) →
      ¬((rspOf c.m0).toNat - fsz - hashManyStack c.S ≤ a.toNat ∧ a.toNat < (rspOf c.m0).toNat - fsz) →
      st2.data.dmem.get? a = st1.data.dmem.get? a := fun a h1 h2 => hso' a fun h => h.elim
    (fun h => h1 (by have := InRange.toNat (by unfold NoWrap; rw [hoN]; omega) h; rw [hoN] at this; omega))
    fun h => h2 (by
      have := InRange.toNat (by unfold NoWrap; rw [cs]; omega) h
      rw [cs] at this
      omega)
  have hslot : ∀ x < 16384, st2.data.dmem.get? (c.tile + BitVec.ofNat 64 x) =
      st1.data.dmem.get? (c.tile + BitVec.ofNat 64 x) := fun x hx => by
    have := toNat_add_ofNat c.tile x (by omega)
    exact keep _ (by rw [this]; omega) (by rw [this]; omega)
  have hpI := hs.img
  have hkI := c.kept_le_img
  have hsl : ∀ s < c.perTile, ∀ b < c.img, s * c.img + b < 16384 := fun s hs' b hb => by
    have := Nat.mul_le_mul_right c.img (show s + 1 ≤ c.perTile by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    have := c.perTile_mul
    omega
  refine ⟨⟨fun a ha => ?_, fun a h => .inl (hrc a h),
    fun r b n hr i hi h => hA.outer r b n hr (by simp [cutC]) i hi (hrc _ h), hsv.2, hsv.1⟩,
    (fun cc hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => .inl (inLim_frame (by rw [hb0, region0 (A := cutH) (k := k)
        (g := gC [] [] [] (cutC.envAt k g st.data) st2.data) (d := st2.data) rfl h17])
      (fun q hq => by
        simp only [cutC, List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact ⟨rfl, by decide⟩)
      (h.elim id False.elim)), ⟨ht, hgl, ⟨hdf2, fun a ha => ?_, fun s hs' b hb => ?_,
        fun s hs' b hb => absurd hs' (Nat.not_lt_zero _), ?_⟩⟩⟩
  · exact hso' a fun h => ha (.inr (.inl h))
  · -- `Fr`.
    rw [← hFr1 a ha]
    refine hso' a fun h => ha (h.elim (fun h => .inl (inRange_sub h (by rw [hoN]; omega)
      (by rw [hoN]; omega))) fun h => .inr (inRange_sub h (by rw [cs, hstN]; omega)
      (by rw [cs, hstN]; omega)))
  · rw [hslot _ (hsl s hs' b (by omega))]
    exact hmem1.zero s hs' b hb
  · -- The digests: those of the tiles before, then the tile's.
    have hdig := leafDigests_add (s := true) (r := c.rb) (i := c.img) (st := c.st0) (rows := c.rowB)
      (a := t * c.pt) (b := c.nr t)
    show BytesAt st2.data.dmem c.out (c.dig (t * c.pt + c.nr t))
    rw [show c.dig (t * c.pt + c.nr t) = _ from hdig]
    refine bytesAt_append (fun i hi => ?_) ?_
    · have hi' : i < 32 * (t * c.pt) := by rwa [length_leafDigests] at hi
      have := toNat_add_ofNat c.out i (by omega)
      rw [keep _ (by rw [this]; omega) (by rw [this]; omega)]
      exact hmem1.out i hi
    · rw [length_leafDigests, ← hashMany_tile (d := st1.data.dmem) (tile := c.tile) (K := c.kept)
        (Nat.min_comm _ _) (by rw [hs.rows]; exact Nat.mul_le_mul_right _ hend)
        (fun j hj b hb => hmem1.zero j (by omega) b hb) (fun j hj b hb => hmem1.fill j hj b hb)]
      have h := hbytes
      simp only [hr8, hr9N, hrdi, hrsiN, hrcx, himgN, Nat.mul_div_cancel_left _ (show 0 < 32 by decide)] at h
      have hstB : bytesOf st1.data.dmem (c.h + BitVec.ofNat 64 24) 200 =
          bytesOf c.m0.dmem (c.h + 24#64) 200 :=
        bytesOf_congr fun i hi => hsame _ (hpre.not_frame hbufS hi) fun h => h.elim
          (fun h => by
            have := InRange.toNat (by unfold NoWrap; rw [hstN]; omega) h
            rw [toNat_add_ofNat _ _ (by omega), hh24, hstN] at this
            have := hbufS.2.2
            unfold Apart at this
            rw [hh24, hstN] at this
            omega)
          fun h => by
            have := InRange.toNat (by unfold NoWrap; omega) h
            rw [toNat_add_ofNat _ _ (by omega), hh24] at this
            omega
      rw [hstB] at h
      exact h

/-- **The call of `hash_many_from_state_uninit`** on the tile's slots: the digests of its rows. -/
theorem stepC {rt : Runtime} (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run rt c tr) {t : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH cutC (PF c t) g st) :
    Eventually tr (fun st' => ∃ g', At2 k c.m0 fsz c.Out NoH cutH (PH c t) g' st') st :=
  (stepC_call hp hpre hs hr.toRunLib hA).bindR fun _ h => h.2 hr

omit [Host] in
/-- A tile's first rows' tails advanced by a tile. -/
theorem adv_ofNat (x : BitVec 64) (a b : Nat) :
    BitVec.ofNat 64 a + (x + BitVec.ofNat 64 b) = x + BitVec.ofNat 64 (b + a) := by
  rw [BitVec.add_comm, BitVec.add_assoc, add_ofNat']

omit [Host] in
/-- `Mem` with no slot filled holds for any tile. -/
theorem Mem.retile {d : MachineData} {done t t' : Nat} (h : Mem c d done t 0) : Mem c d done t' 0 :=
  ⟨h.df, h.fr, h.zero, fun _ hs => absurd hs (Nat.not_lt_zero _), h.out⟩

/-- **After a tile's digests**: the next tile's head, or the return after the last tile. -/
theorem stepH {rt : Runtime} (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run rt c tr) {t : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH cutH (PH c t) g st) :
    Eventually tr
      (fun st' => Done c st' ∨ ∃ g', At2 k c.m0 fsz c.Out NoH cutL (PL c (t + 1)) g' st') st := by
  obtain ⟨ht, hgl, hmem⟩ := hA.p
  have h17 := base17 hA
  have hb0 := region0 (A := cutH) (k := k) (d := st.data) rfl h17
  obtain ⟨hbN, htN, hstN, hSn, hnR, hR8⟩ := hpre.nums
  have hfs : fsz = 16640 := rfl
  have hntl := hs.nt_le
  have hcnt := hs.count_lt
  have hlast : ∀ b, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.var 53) (.lit 1)) (.var 52))).eval
      (cutH.envAt k g st.data) = b → (t + 1 = c.nt ↔ b = false) := fun b hb => by
    rw [← cond_ne hb]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hgl.tt, hgl.nt, add_ofNat']
    rw [ofNat_inj (by omega) (by omega)]
  refine At2.walkR hr.lift hp hA (hpre.cut_in hA rfl rfl rfl) wH (by simp [AllOf, Stop.RetOk])
    ⟨fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩ <;>
    obtain ⟨hm, hc, hpc⟩ := hl <;> simp only [CondsOk, AllOf] at hc
  · -- The next tile.
    have hne : t + 1 ≠ c.nt := fun h => absurd ((hlast _ hc.1).mp h) (by decide)
    have ht1 : t + 1 < c.nt := by omega
    have hfull := hs.nr_full ht1
    have hlc := hs.lt_count ht1
    have hkI := c.kept_le_rb
    have hkeep : ∀ i, i ≠ 53 → i ≠ 54 → i ≠ 55 → i ≠ 57 → gOf σHL (cutH.envAt k g st.data) i = g i :=
      fun i h1 h2 h3 h4 => gOf_keep (by
        simp only [σHL, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl) <;> simp <;> omega)
    have hcb : cbSym.eval (cutH.envAt k g st.data) = BitVec.ofNat 64 c.cb := by
      show BinOp.apply .mul .W64 (g 50) (g 49) = _
      simp only [BinOp.apply, low_W64, ext_W64, hgl.pt, hgl.rb, mul_ofNat]
    have htt : (Sym.bin .add .W64 (.var 53) (.lit 1)).eval (cutH.envAt k g st.data) =
        BitVec.ofNat 64 (t + 1) := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, envAt_vars, hgl.tt, add_ofNat']
    have h8 : (cutH.envAt k g st.data).vars 8 = BitVec.ofNat 64 c.count := by
      show g 8 = _
      rw [show g 8 = reg c.m0 .r8 from hA.fixed.regs .r8]; apply BitVec.eq_of_toNat_eq; simp
    refine .done _ (.inr ⟨_, hA.next (B := cutL) (P' := PL c (t + 1)) (H' := NoH) hm hpc (σ := σHL)
      (p := 4) (lim := wLim) okHL (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (cov_frame cutH cutL rfl rfl rfl rfl h17 ((hkeep 17 (by decide) (by decide) (by decide)
        (by decide)).trans h17) wLim_frame)
      ⟨ht1, ⟨fun j h1 h2 => (hkeep j (by omega) (by omega) (by omega) (by omega)).trans
          (hgl.low j h1 h2), (hkeep 48 (by decide) (by decide) (by decide) (by decide)).trans hgl.img,
        (hkeep 49 (by decide) (by decide) (by decide) (by decide)).trans hgl.rb,
        (hkeep 50 (by decide) (by decide) (by decide) (by decide)).trans hgl.pt,
        (hkeep 51 (by decide) (by decide) (by decide) (by decide)).trans hgl.kept,
        (hkeep 52 (by decide) (by decide) (by decide) (by decide)).trans hgl.nt, ?_, ?_, ?_, ?_⟩,
        (Mem.retile (t := t) (by rw [← hfull]; exact hmem)).keep hpre hb0 (Nat.le_of_lt hlc)
          (Nat.zero_le _) hm.df (hm.sameOutside_within hA.wf (edgeOk2_writes okHL))⟩⟩)
    · rw [gOf_some (by rfl)]; exact htt
    · rw [gOf_some (by rfl)]
      show BinOp.apply .add .W64 (cbSym.eval _) (g 54) = _
      simp only [BinOp.apply, low_W64, ext_W64, hcb, hgl.src0, adv_ofNat]
      rw [Nat.add_assoc, ← Nat.succ_mul]
    · rw [gOf_some (by rfl)]
      show BinOp.apply .add .W64 (cbSym.eval _) (g 55) = _
      simp only [BinOp.apply, low_W64, ext_W64, hcb, hgl.src1, adv_ofNat]
      rw [Nat.add_assoc, ← Nat.succ_mul]
    · rw [gOf_some (by rfl)]
      exact nrSym_eval hs htt h8 hgl.pt (Nat.le_of_lt hlc)
  · -- The last tile: the return.
    have hl : ¬t + 1 < c.nt := fun h => by
      have := (hlast _ hc.1).mpr rfl
      omega
    have hw : writesWithin wH.S1 [(0, 0, fsz)] = true := by
      have := okHret
      simp only [exitOk, Bool.and_eq_true] at this
      exact this.2
    have hsame := hm.sameOutside_within hA.wf hw
    refine Eventually.monoR (staged_exit hs hA rfl hpre hm hpc okHret
      ⟨hmem.fr, by rw [← hs.nr_last ht hl]; exact hmem.out⟩ hmem.df fun i hi => ?_) fun _ h => .inl h
    obtain ⟨hoN, honw, hoap⟩ := hpre.out_toNat (a := i) (l := 32 * c.count - i) (by omega) (by omega)
    refine hsame _ fun ⟨q, hq, b, sz, hbr, h1, h2⟩ => ?_
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb0, Option.some.injEq, Prod.mk.injEq] at hbr
    obtain ⟨rfl, -⟩ := hbr
    simp only at h1 h2
    rw [hoN] at h1 h2
    omega

/-- **The outer loop**: from tile `t`'s head, the return. -/
theorem outer {rt : Runtime} (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run rt c tr) :
    ∀ n t (g : Nat → BitVec 64) (st : MachineState), c.nt - t = n →
      At2 k c.m0 fsz c.Out NoH cutL (PL c t) g st → Eventually tr (Done c) st := by
  intro n
  induction n with
  | zero =>
    intro t g st hn hA
    have := hA.p.1
    omega
  | succ n ih =>
    intro t g st hn hA
    refine (stepL hp hpre hs hr.toRunLib hA).bindR fun st1 ⟨g1, h1⟩ => (stepX hp hpre hs hr.toRunLib h1).bindR
      fun st2 ⟨g2, h2⟩ => (stepC hp hpre hs hr h2).bindR fun st3 ⟨g3, h3⟩ =>
        (stepH hp hpre hs hr h3).bindR fun st4 h4 => ?_
    rcases h4 with h4 | ⟨g4, h4⟩
    · exact .done _ h4
    · exact ih (t + 1) g4 st4 (by omega) h4

/-- **The `Staged` arm** from the entry's first `div` to the first tile's head, or to the return with no digests. -/
theorem staged_head {rt : Runtime} (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : RunLib rt c tr) {st1 : MachineState}
    (hm : Match (entry.envAt k (gE c) c.m0) wEntry.S3 st1.data) (hpc : st1.pc = Host.addrOf (k + 32)) :
    Eventually tr (fun st => (Done c st ∧ c.count = 0) ∨ ∃ g, At2 k c.m0 fsz c.Out NoH cutL (PL c 0) g st) st1 :=
  (staged_div hp hpre hs hr hm hpc).bindR fun _ hA => (staged_memset hp hpre hs hr hA).bindR
    fun _ ⟨_, h2⟩ => (staged_afterMemset hp hpre hs hr h2).bindR fun _ h3 => h3.elim (fun h => .done _ (.inl h))
      fun ⟨_, h3⟩ => (staged_toL hp hpre hs hr h3).monoR fun _ h => .inr h

/-- **The `Staged` arm**, from the entry's first `div`. -/
theorem staged {rt : Runtime} (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run rt c tr) {st1 : MachineState}
    (hm : Match (entry.envAt k (gE c) c.m0) wEntry.S3 st1.data)
    (hpc : st1.pc = Host.addrOf (k + 32)) : Eventually tr (Done c) st1 :=
  (staged_head hp hpre hs hr.toRunLib hm hpc).bindR fun st4 h => h.elim (fun h => .done _ h.1)
    fun ⟨g4, h4⟩ => outer hp hpre hs hr _ 0 g4 st4 rfl h4

/-- A hasher with the tag `1`, as `Stg` reads it. -/
theorem Pre.stg (hpre : Pre c) (htag : c.tag = 1) : Stg c := by
  obtain ⟨hrows, hrb, himg, himgLe, hT⟩ := hpre.staged htag
  exact ⟨htag, hrows, hrb, himg, by simpa [stageTileBytes] using himgLe,
    by simpa [stageTileBytes] using hT, hpre.rowsLt, hpre.outLt⟩

/-- **The first call of `hash_many_from_state_uninit`**, by the hasher's tag: on the rows in place (`Direct`), or on the first tile (`Staged`). -/
@[expose] def FirstCall (rt : Runtime) (k : Nat) (c : Call) (st : MachineState) : Prop :=
  (c.tag ≠ 1 ∧ st.pc = Kraken.label! hashManySym ∧ retOf st.data = Host.addrOf (k + 44) ∧ HashManyPre rt c.S st.data ∧
    reg st.data .rdi = c.rows ∧ reg st.data .rsi = reg c.m0 .rdx ∧ reg st.data .rdx = BitVec.ofNat 64 c.rb ∧
    reg st.data .rcx = c.h + 16#64 ∧ reg st.data .r8 = c.out ∧ (reg st.data .r9).toNat = 32 * c.count) ∨
  (c.tag = 1 ∧ TileCall rt k c 0 st)

/-- **With digests to write, the run reaches its first call** (`FirstCall`), from the contracts of `memset` and `memcpy` alone. -/
theorem leaf_hash_call {rt : Runtime} (hp : Placed code k) (hpre : Pre c) (hr : RunLib rt c tr) (h0 : 0 < c.count) :
    Eventually tr (FirstCall rt k c) ⟨c.m0, Host.addrOf k⟩ := by
  refine entry_spec hp hpre hr (fun ht hA st1 hm hpc => ?_) fun htag st1 hm hpc => ?_
  · obtain ⟨⟨-, h1, h2, h3, h4, h5, h6⟩, -, -, h7⟩ := direct_at hpre hr ht hA hm
    exact .done _ (.inl ⟨ht, hpc.1, hpc.2, h7, h1, h2, h3, h4, h5, h6⟩)
  · have hs := hpre.stg htag
    refine (staged_head hp hpre hs hr hm hpc).bindR fun _ h => h.elim (fun h => absurd h.2 (by omega)) fun ⟨_, h1⟩ =>
      (stepL hp hpre hs hr h1).bindR fun _ ⟨_, h2⟩ => (stepX hp hpre hs hr h2).bindR fun _ ⟨_, h3⟩ =>
        (stepC_call hp hpre hs hr h3).monoR fun _ h => .inr ⟨htag, h.1⟩

/-- **`LeafHasher::hash`'s run** under any step relation the run goes under (`Run`). -/
theorem leaf_hash_run {rt : Runtime} (hp : Placed code k) (hpre : Pre c) (hr : Run rt c tr) :
    Eventually tr (Done c) ⟨c.m0, Kraken.label! leafHashSym⟩ := by
  rw [show Kraken.label! leafHashSym = Host.addrOf k from (hp.label (j := 0) rfl).trans (by rw [Nat.add_zero])]
  exact entry_spec hp hpre hr.toRunLib (fun ht hA _ hm hpc => direct_call hp hpre hr ht hA hm hpc)
    fun htag _ hm hpc => staged hp hpre (hpre.stg htag) hr hm hpc

/-- The contracts of `memset` and `memcpy` make `step1` a relation the run goes under up to its calls of `hash_many_from_state_uninit`. -/
theorem RunLib.ofLib {rt : Runtime} (hMS : MemsetSpec rt c.S) (hMC : MemcpySpec rt c.S) (hd : DataRule rt c.Wr c.m0) :
    RunLib rt c (step1 Host.exe) :=
  ⟨fun _ _ h => Kraken.Effects.AllAcc.step1 h,
    fun m ⟨h1, h2, h3, _⟩ => hMC m ⟨h1, h2, h3⟩, fun m ⟨h1, h2, h3, _⟩ => hMS m ⟨h1, h2, h3⟩, hd⟩

/-- The callees' contracts make `step1` a relation the run goes under. -/
theorem Run.ofCallees {rt : Runtime} (hc : LeafHashCallees rt c.S) (hd : DataRule rt c.Wr c.m0) :
    Run rt c (step1 Host.exe) :=
  let ⟨hHM, hMS, hMC⟩ := hc
  ⟨.ofLib hMS hMC hd, fun m h => hHM m h.1⟩

/-- `hash_many_from_state_uninit`'s confined contract makes `step0In` within `c.Rd` and `c.Wr` a
relation the run goes under, `memset` and `memcpy` one step each. -/
theorem Run.ofIn (hHM : ProverAsm.Keccak.X64.HashManySpecIn c.S) (rt : Runtime) (hb : rt.budget ≤ c.S)
    (hd : DataRule rt c.Wr c.m0) : Run rt c (step0In Host.exe rt c.Rd c.Wr) :=
  ⟨⟨fun _ _ h => .single (.inl (step1Acc_iff.mp h)), ProverAsm.Keccak.X64.memcpy_specR hb,
    ProverAsm.Keccak.X64.memset_specR hb, hd⟩, hHM.specR hb⟩

end

/-- **`LeafHasher::hash`'s contract, its accesses confined**, with a scratch stack of `S` bytes for
`memset` and `memcpy`, for every runtime `rt` (a step of `step0In` only names it for `calloc`):
`LeafHashSpec S`, each step of the run reading only `leafHashRd` and writing only `leafHashWr` of the
entry state, a call of `memset` or `memcpy` one step within them (`step0In`, `LeafCallIn`). -/
def LeafHashSpecIn [Host] (S : Nat) : Prop :=
  ∀ rt, rt.budget ≤ S → ∀ m, LeafHashPre rt S m →
    Eventually (step0In Host.exe rt (leafHashRd S m) (leafHashWr S m)) (RetOf (LeafHashPost S) m)
      ⟨m, Kraken.label! leafHashSym⟩

/-- **`LeafHasher::hash` meets its confined contract**, given `hash_many_from_state_uninit`'s. -/
theorem leaf_hash_specIn [Host] {k : Nat} (hp : Placed code k) {S : Nat}
    (hHM : ProverAsm.Keccak.X64.HashManySpecIn S) : LeafHashSpecIn S := fun rt hb m0 hpre =>
  leaf_hash_run (c := ⟨S, m0⟩) hp (Pre.of hpre) (Run.ofIn hHM rt hb hpre.1)

/-- **`LeafHasher::hash` meets its contract**, given its callees'. -/
theorem leaf_hash_correct [Host] {rt : Runtime} {k : Nat} (hp : Placed code k) {S : Nat} (hc : LeafHashCallees rt S) :
    LeafHashSpec rt S := fun m0 hpre =>
  leaf_hash_run (c := ⟨S, m0⟩) hp (Pre.of hpre) (Run.ofCallees hc hpre.1)

end

#guard_axioms leaf_hash_correct
#guard_axioms leaf_hash_specIn

end ProverAsm.Commit.X64.LeafHash
