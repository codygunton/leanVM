module

public import ProverAsm.Runtime.X64.EnvLookup.Closure
public import ProverAsm.Runtime.X64.CallRule
import all ProverAsm.Runtime.X64.EnvLookup.Walks
import ProverAsm.Runtime.X64.Reserve
import ProverAsm.Runtime.Bytes
import ProverAsm.Runtime.BarFix
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `std::env::var::inner` at the key `DBG_PROF`

`envVar_dbg`: `EnvVarDbgProfSpec`, from `GetenvDbgProfSpec`, the one premise about the process, `memcpy`'s contract and the two functions' places in
the program. The function copies the key to its frame, puts a zero byte after it, finds this zero byte at the key's length, calls `getenv`'s
closure (`Closure.closure_spec`) and stores `Err(VarError::NotPresent)`: `2 ^ 64 - 1` at `8` of the result, then `1` at `0`.
-/

namespace ProverAsm.Runtime.X64.EnvLookup.Inner

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime.X64.FinishGrow (NoH)
open ProverX64V3Clmul.Runtime.EnvVarInner

set_option Elab.async false

@[expose] public section

/-- The blocks of the cuts: the result's first 16 bytes and `memcpy`'s GOT slot. -/
def blks [Kraken.Labels] (m : MachineData) : List (BitVec 64 × Nat) := [(reg m .rdi, 16), (gotAddr "memcpy", 8)]

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m : MachineData) : Nat → BitVec 64 := entryG m 464 [(gotLabel "memcpy", 8)]

/-- The frame's base. -/
abbrev fb (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 464

/-- After `memcpy`: the key's copy at `16` of the frame. -/
def KeyP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ σ, RtNow rt σ0 σ m d) ∧ BytesAt d.dmem (fb m + 16#64) dbgProfKey

/-- After the closure: the tag "no value" at `400` of the frame. -/
def NoneP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ σ, RtNow rt σ0 σ m d) ∧ ∀ i < 8, d.dmem.get? (fb m + 400#64 + BitVec.ofNat 64 i) = some (byteOf 18446744073709551615#64 i)

end

public section

section
variable [Host] {rt : Runtime} {k S S0 : Nat} {σ : RtState} {m : MachineData}

/-- `memcpy`'s GOT slot is a block of the image's. -/
theorem slot_blk (h : RtPre rt S σ m) : OwnBlk S σ m (gotAddr "memcpy", 8) ∧ SlotBound m "memcpy" := by
  have hl : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨h1, h2, h3⟩ := h.2.2.2.2.1.1 _ hl
  exact ⟨⟨Nat.succ_pos 7, h2, fun i hi ↦ ⟨h1.1 i hi, h3 i hi, h.2.2.2.2.2 _ hl i hi⟩⟩, h1⟩

theorem regs (h : EnvVarPre rt S σ m) (hS : 464 ≤ S) : RtRs S 464 σ m (frameL 464 m (blks m)) [2] := by
  obtain ⟨hrt, -, -, -, -, -, -, hmap, hnw, hgot, hoff, -, -⟩ := h
  have hr : OwnBlk S σ m (reg m .rdi, 16) := ⟨Nat.succ_pos 15, by unfold NoWrap at hnw ⊢; simp only; omega, fun i hi ↦ by
    have hi : i < 32 := Nat.lt_trans hi (by decide : 16 < 32)
    exact ⟨hmap i hi, hoff i hi⟩⟩
  refine .of hrt hS (fun b hb ↦ ?_) (fun r b hb hro ↦ ?_) ?_
  · simp only [blks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    exacts [hr, (slot_blk hrt).1]
  · rcases r with _ | _ | r <;> simp only [blks, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at hb <;> subst hb
    · exact fun l hl i hi hq ↦ hgot l hl i hi (by unfold InRange at hq ⊢; simp only at hq; omega)
    · exact absurd (by decide) hro
  · simp only [blks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true, false_implies,
      implies_true]
    exact ProverAsm.Runtime.X64.Reserve.apart_of (P := InRange (reg m .rdi) 32) (Q := fun q ↦ ¬ InRange (reg m .rdi) 32 q) (by decide) (by decide)
      (fun i hi ↦ inRange_base_add (Nat.lt_trans hi (by decide))) (fun i hi ↦ hgot "memcpy" (by decide) i hi) fun _ h h' ↦ h' h

theorem entry_regions (m : MachineData) : entry.regions (g0 m) = frameL 464 m (blks m) := by
  show [(g0 m 17, 472), (g0 m 5, 16), (g0 m 18, 8)] = _
  have h18 : g0 m 18 = gotAddr "memcpy" := by unfold g0 entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl
  rw [h18, g0, entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m 464 17, 472), (fixedG m 464 Reg64.rdi.idx, 16), _] = _
  rw [fixedG_reg]
  rfl

theorem mid_regions {Out : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} {i ret : Nat} {rs : List (Reg64 × Sym)} {ws : List Write}
    (hA : At2 k m 464 Out NoH (mid i ret rs ws) P g st rel) : (mid i ret rs ws).regions g = frameL 464 m (blks m) := by
  have h18 := label_ghost hA (l := gotLabel "memcpy") (r := 2) (j := 18) (n := 8) (by simp [mid]) rfl
  have h17 : g 17 = rspOf m - BitVec.ofNat 64 464 := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  show [(g 17, 472), (g 5, 16), (g 18, 8)] = _
  rw [h17, h18, show g 5 = reg m .rdi from hA.fixed.regs .rdi]
  rfl

/-- **The entry.** -/
theorem entry_at (h : EnvVarPre rt S σ m) (hS : 464 ≤ S) :
    At2 k m 464 (RtOut σ S 464 m) NoH entry (fun _ d ↦ d = m) (g0 m) ⟨m, Host.addrOf k⟩ (rtRel σ.own) := by
  have hO := regs h hS
  have hreg := entry_regions m
  refine (At2.entry2 (hO.wf hreg rfl) (fun w hw i hi ↦ ?_) (fun r b n hr i hi ↦ (hO.byte r b n (hreg ▸ hr) i hi).2) rfl).toRel
  obtain rfl := List.mem_singleton.mp hw
  have hb : (entry.envAt k (g0 m) m).base 2 = gotAddr "memcpy" := Env.base_eq (n := 8) (by
    show (entry.regions (g0 m))[2]? = _
    rw [hreg]; rfl)
  refine (congrArg (fun b ↦ m.dmem.get? (b + BitVec.ofNat 64 (0 + i))) hb).trans ?_
  rw [Nat.zero_add, (slot_blk h.1).2.get? hi, byteOf, Nat.pow_mul]
  rfl

/-- A pointer into the frame, at a call. -/
theorem frame_ptr {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d) (hreg : env.regions = frameL 464 m (blks m)) {r : Reg64} {o : Nat}
    (hr : S'.reg r = some (.ptr 0 o)) : reg d r = fb m + BitVec.ofNat 64 o := by
  rw [show reg d r = _ from hm.regs r _ hr]
  show env.base 0 + BitVec.ofInt 64 (o : Int) = _
  rw [Env.base_eq (n := 472) (by rw [hreg]; rfl), BitVec.ofInt_natCast]

omit [Host] in
/-- The addresses of a part of the frame. -/
theorem fb_range (hst : StackOk m S) (hS : 464 ≤ S) {o n : Nat} (hn : o + n ≤ 472) {q : BitVec 64}
    (hq : InRange (fb m + BitVec.ofNat 64 o) n q) : (fb m).toNat + o ≤ q.toNat ∧ q.toNat < (fb m).toNat + (o + n) := by
  have h0 := hst.1
  have h1 := hst.2.1
  have hF : (fb m).toNat = (rspOf m).toNat - 464 := frame_nat hst hS
  have h2 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  have hb : (fb m + BitVec.ofNat 64 o).toNat = (fb m).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), hb] at hq
  omega

/-- **From the closure's return to the function's.** -/
theorem none_ret (hp : NativeRustcX64.Placed code k) (h : EnvVarPre rt S σ m) (hS : 464 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA0 : At2 k m 464 (RtOut σ S 464 m) NoH back (NoneP rt σ m) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      EnvVarPost rt S σ m st'.data ∧ st'.data.df = false) st := by
  have hreg0 : (back.envAt k g st.data).regions = frameL 464 m (blks m) := mid_regions hA0
  have hb0 : (back.envAt k g st.data).base 0 = fb m := Env.base_eq (n := 472) (by rw [hreg0]; rfl)
  have hA : At2 k m 464 (RtOut σ S 464 m) NoH none (NoneP rt σ m) g st (rtRel σ.own) :=
    hA0.recut body (⟨0, 400, 8, .lit 18446744073709551615⟩ :: saved) (by simp [back, mid]) (fun p hp' ↦ by
      simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl <;> exact hA0.m.regs _ _ rfl) fun w hw i hi ↦ by
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [hb0, BitVec.ofNat_add, ← BitVec.add_assoc]
        exact hA0.p.2 i hi
      · exact hA0.m.known w hw i hi
  have hreg : none.regions g = frameL 464 m (blks m) := mid_regions hA
  obtain ⟨⟨σ', hnow⟩, -⟩ := hA.p
  refine At2.walk hp hA wNone ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  have hnow' := hnow.leaf (regs h hS) hreg hA.wf rfl hm hm.df (sz := [472, 16, 8]) rfl (L := [(1, 0, 16)]) (by decide +kernel) (by decide)
  obtain ⟨h1, h2, h3⟩ := rt_exit hS hA hm hpc (lim := [(1, 0, 16)]) (by decide +kernel) hnow' (G := InRange (reg m .rdi) 16)
    fun q hq hs hg ↦ by
      rcases inLim_frame h.1.1 hS hreg (by decide) hq with h' | ⟨p, hp', r, b, e, hb, q1, q2⟩
      · exact absurd h' hs
      simp only [none, mid, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact absurd e (by simp)
      · obtain rfl : r = 0 := by simpa using e.symm
        obtain rfl : (reg m .rdi, 16) = b := Option.some.inj hb
        refine absurd ?_ hg
        obtain ⟨i, hi, rfl⟩ := addr_of_range q1 q2
        exact inRange_base_add hi
  have word : ∀ (o v : Nat) (hv : v < 2 ^ 64), (∀ i < 8, st'.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 (o + i)) =
      some (byteOf (BitVec.ofNat 64 v) i)) → WordAt st'.data.dmem (reg m .rdi + BitVec.ofNat 64 o) 8 v := fun o v hv hb ↦
    wordAt_of_digits (Nat.lt_of_lt_of_eq hv (by decide)) fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb i hi, byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.pow_mul]
  have w0 := word 0 1 (by decide) fun t ht ↦ leaf_bytes hm (r := 1) (off := 0) (w := 8) (b := reg m .rdi) (n := 16)
    (by rw [show (none.envAt k g st.data).regions = _ from hreg]; rfl) (by decide) (v := .lit 1) (by decide +kernel) ht
  have w8 := word 8 18446744073709551615 (by decide) fun t ht ↦ leaf_bytes hm (r := 1) (off := 8) (w := 8) (b := reg m .rdi) (n := 16)
    (by rw [show (none.envAt k g st.data).regions = _ from hreg]; rfl) (by decide) (v := .lit 18446744073709551615) (by decide +kernel) ht
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  exact ⟨h1, h2, ⟨σ', h3.post, h3.gift, h3.same, h3.hole, w0, w8⟩, h3.df⟩

/-- **From `memcpy`'s return to the function's**: the scan finds the zero byte at the key's length, and the closure finds no value. -/
theorem key_ret (hp : NativeRustcX64.Placed code k) (h : EnvVarPre rt S σ m) (hS : S0 + 512 ≤ S)
    (hc : ∀ σ1, Spec (Kraken.label! Closure.label) (Closure.Pre rt (S0 + 48) σ1) (fun m m' ↦
      ∃ σ', RtBack rt (S0 + 48) σ1 σ' (InRange (reg m .rdi) 8) m m' ∧
        ∀ i < 8, m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = some (byteOf 18446744073709551615#64 i)))
    {g : Nat → BitVec 64} {st : MachineState} (hA0 : At2 k m 464 (RtOut σ S 464 m) NoH copied (KeyP rt σ m) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      EnvVarPost rt S σ m st'.data ∧ st'.data.df = false) st := by
  have hS464 : 464 ≤ S := by omega
  have hreg0 : (copied.envAt k g st.data).regions = frameL 464 m (blks m) := mid_regions hA0
  have hb0 : (copied.envAt k g st.data).base 0 = fb m := Env.base_eq (n := 472) (by rw [hreg0]; rfl)
  have hbyte : ∀ (j : Nat) (hj : j < 8) (x : Nat), byteOf (BitVec.ofNat 64 x) 0 = dbgProfKey[j] →
      st.data.dmem.get? ((copied.envAt k g st.data).base 0 + BitVec.ofNat 64 (16 + j + 0)) = some (byteOf (BitVec.ofNat 64 x) 0) :=
    fun j hj x hx ↦ by
    rw [hx, hb0, Nat.add_zero, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hA0.p.2 j hj
  have hA : At2 k m 464 (RtOut σ S 464 m) NoH key (KeyP rt σ m) g st (rtRel σ.own) :=
    hA0.recut ((.r14, .lit 8) :: body) (keyW ++ saved) (by simp [copied, mid]) (fun p hp' ↦ by
      rcases List.mem_cons.mp hp' with rfl | hp'
      · refine (hA0.m.regs .r14 (.var 3) rfl).trans ((hA0.fixed.regs .rdx).trans (BitVec.eq_of_toNat_eq ?_))
        exact h.2.2.2.1
      · exact hA0.m.regs _ _ (by
          simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hp'
          rcases hp' with rfl | rfl | rfl | rfl <;> rfl)) fun w hw i hi ↦ by
      rcases List.mem_append.mp hw with hw | hw
      · simp only [keyW, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> obtain rfl := Nat.lt_one_iff.mp hi
        exacts [hbyte 0 (by decide) 68 (by decide), hbyte 1 (by decide) 66 (by decide), hbyte 2 (by decide) 71 (by decide), hbyte 3 (by decide) 95 (by decide),
          hbyte 4 (by decide) 80 (by decide), hbyte 5 (by decide) 82 (by decide), hbyte 6 (by decide) 79 (by decide), hbyte 7 (by decide) 70 (by decide)]
      · exact hA0.m.known w hw i hi
  have hreg : key.regions g = frameL 464 m (blks m) := mid_regions hA
  obtain ⟨⟨σ1, hnow0⟩, hcopy⟩ := hA.p
  obtain ⟨hrt, hal, hdf, -, -, -, -, hmap, hnw, hgot, hoff, ⟨lw, lmap, lnw, lgot, loff⟩, hslots⟩ := id h
  obtain ⟨sb, snw, -, sap, soff⟩ := hslots "getenv" (by simp)
  refine At2.walk hp hA wKey ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hsp : rspOf st1.data = fb m := rsp_base hm rfl (n := 472) (by
    show (key.regions g)[0]? = _
    rw [hreg]; rfl)
  have hk : KeptRel (rtRel σ.own) m.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hnow := hnow0.leaf (regs h hS464) hreg hA.wf rfl hm hm.df (sz := [472, 16, 8]) rfl (L := [(0, 0, 464)]) (by decide +kernel) (by decide)
  have hS1 : S0 + 48 + 464 ≤ S := by omega
  have hrdi : reg st1.data .rdi = fb m + BitVec.ofNat 64 400 := frame_ptr hm hreg rfl
  have hrsi : reg st1.data .rsi = fb m + BitVec.ofNat 64 16 := frame_ptr hm hreg rfl
  have lockB : OwnBlk S σ m (addrOf envLockLabel, 12) := ⟨Nat.succ_pos 11, lnw, fun i hi ↦ ⟨lmap i hi, (loff i hi).2.1, (loff i hi).1⟩⟩
  have slotB : OwnBlk S σ m (gotAddr "getenv", 8) := ⟨Nat.succ_pos 7, snw, fun i hi ↦ ⟨sb.1 i hi, soff i hi⟩⟩
  obtain ⟨outB, outS⟩ := frame_blk (o := 400) (n := 24) hrt hnow hS1 hsp hk (by decide) (by decide) (by decide)
  obtain ⟨keyB, keyS⟩ := frame_blk (o := 16) (n := 9) hrt hnow hS1 hsp hk (by decide) (by decide) (by decide)
  -- a block off the stack holds the entry's bytes
  have keep : ∀ b : BitVec 64 × Nat, OwnBlk S σ m b → ∀ i < b.2, st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      m.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    keep_blk hrt hS464 hA hreg hm (lim := [(0, 0, 464)]) (by decide +kernel) (by decide) (hb.byte i hi) fun p hp' r _ e ↦ by
      have : p.1 = 0 := by
        simp only [key, mid, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hp'
        rw [hp']
      omega
  have apart : ∀ b : BitVec 64 × Nat, OwnBlk S σ m b → Apart (fb m + BitVec.ofNat 64 400) 24 b.1 b.2 := fun b hb ↦
    ProverAsm.Runtime.X64.Reserve.apart_of (P := scratchRet m S) (Q := fun q ↦ ¬ scratchRet m S q) (by decide) hb.pos outS
      (fun i hi ↦ (hb.byte i hi).2.2) fun _ h h' ↦ h' h
  have hkey : BytesAt st1.data.dmem (fb m + BitVec.ofNat 64 16) (dbgProfKey ++ [0]) := by
    have hbs : (key.envAt k g st.data).regions[0]? = some (fb m, 472) := by
      show (key.regions g)[0]? = _
      rw [hreg]; rfl
    have e8 := leaf_bytes hm (r := 0) (off := 24) (w := 1) (n := 472) hbs (by decide) (v := .lit 0) (by decide +kernel) (t := 0) (by decide)
    have hnone : ∀ i < 8, findWrite 0 (16 + i) Inner.wKey.S0.mem = Option.none := by decide +kernel
    intro i hi
    have hi9 : i < 9 := hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    by_cases h8 : i < 8
    · rw [hm.mem 0 (fb m) 472 hbs (16 + i) (by omega)]
      unfold memByte
      rw [hnone i h8]
      simp only
      have := hcopy i h8
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add] at this
      rw [List.getElem_append_left h8]
      exact this
    · obtain rfl : i = 8 := by omega
      exact e8.trans (congrArg some (show byteOf 0#64 0 = (0 : UInt8) by decide))
  refine Eventually.bind (rt_call (B := back) (P' := NoneP rt σ m) (regs h hS464) hrt hA hreg hm hpc hS1 hsp hnow (hc σ1)
    ⟨hnow.pre hrt hS1 hsp hk, hnow.df, ?_, hrdi ▸ outB, ?_, lockB.move hnow hrt.1 hS1 hsp hk, lgot,
      lw.of_agree fun i hi ↦ keep _ lockB i (Nat.lt_trans hi (by decide : 4 < 12)), slotB.move hnow hrt.1 hS1 hsp hk,
      sb.of_agree fun i hi ↦ keep _ slotB i hi, hrdi ▸ apart _ lockB, hrdi ▸ apart _ slotB, sap, hrsi ▸ hkey, hrsi ▸ keyB.noWrap, ?_⟩
    rfl (res := []) (lim := [(0, 0, 464)]) (clim := [(0, 400, 408)]) (p := 3) (by decide +kernel) (by decide) rfl rfl (by decide +kernel)
    fun st2 ⟨σ', hback, hw⟩ ↦ ⟨σ', _, hback, fun q hq ↦ ?_, fun hn ↦ ⟨⟨σ', hn⟩, by rwa [hrdi] at hw⟩⟩)
    fun st2 ⟨g', hB⟩ ↦ none_ret hp h hS464 hB
  · rw [hsp, frame_nat hrt.1 hS464]
    have := hrt.1.1
    omega
  · rw [hrdi]
    refine fun l hl i hi hq ↦ hrt.2.2.2.2.2 l hl i hi ?_
    have := (inRange_iff outB.noWrap).mp hq
    obtain ⟨j, hj, e⟩ := addr_of_range this.1 this.2
    rw [e]
    exact outS j hj
  · rw [hrsi]
    refine fun i hi ↦ ⟨(keyB.byte i hi).2.1, (keyB.byte i hi).2.2, fun hq ↦ ?_⟩
    have := (inRange_iff lnw).mp hq
    obtain ⟨j, hj, e⟩ := addr_of_range this.1 this.2
    have hs := keyS i hi
    rw [e] at hs
    exact (loff j hj).1 hs
  · rw [hrdi] at hq
    obtain ⟨q1, q2⟩ := fb_range hrt.1 hS464 (by decide) hq
    refine ⟨(0, 400, 408), List.mem_singleton_self _, fb m, 472, ?_, q1, q2⟩
    show (key.regions g)[0]? = _
    rw [hreg]; rfl

/-- **The lookup of `DBG_PROF` when it is unset**: `EnvVarDbgProfSpec`. The premise about the process is `hge`. -/
theorem envVar_dbg {k' : Nat} (hp : NativeRustcX64.Placed code k) (hp' : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code k')
    (hge : GetenvDbgProfSpec rt S0) (hmc : MemcpySpec rt S0) (hS : S0 + 512 ≤ S) : EnvVarDbgProfSpec rt S := by
  intro σ m h
  rw [show Kraken.label! envVarLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hS464 : 464 ≤ S := by omega
  have hO := regs h hS464
  have hreg := entry_regions m
  have hA := entry_at (k := k) h hS464
  obtain ⟨hrt, hal, hdf, hlen, hkey, hknw, hks, -⟩ := id h
  refine At2.walk hp hA wEntry ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hsp : rspOf st1.data = fb m := rsp_base hm rfl (n := 472) (by
    show (entry.regions (g0 m))[0]? = _
    rw [hreg]; rfl)
  have hk : KeptRel (rtRel σ.own) m.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hS1 : S0 + 464 ≤ S := by omega
  have hnow := (RtNow.entry hrt hdf).leaf hO hreg hA.wf rfl hm hm.df (sz := [472, 16, 8]) rfl (L := [(0, 0, 464)]) (by decide +kernel) (by decide)
  have hpre := hnow.pre hrt hS1 hsp hk
  have hrdi : reg st1.data .rdi = fb m + BitVec.ofNat 64 16 := frame_ptr hm hreg rfl
  have hrsi : reg st1.data .rsi = reg m .rsi := (hm.regs .rsi (.var 4) rfl).trans (hA.fixed.regs .rsi)
  have hrdx : (reg st1.data .rdx).toNat = 8 := (congrArg BitVec.toNat ((hm.regs .rdx (.var 3) rfl).trans (hA.fixed.regs .rdx))).trans hlen
  obtain ⟨dstB, dstS⟩ := frame_blk (o := 16) (n := 8) hrt hnow hS1 hsp hk (by decide) (by decide) (by decide)
  -- the key's bytes are the entry's: they are off the stack, and the walk wrote the frame only
  have hsrc : BytesAt st1.data.dmem (reg st1.data .rsi) dbgProfKey := by
    rw [hrsi]
    refine fun i hi ↦ (hm.sameOutside_within hA.wf (lim := [(0, 0, 464)]) (by decide +kernel) _ fun hq ↦ ?_).trans (hkey i hi)
    rcases inLim_frame hrt.1 hS464 hreg (by decide) hq with h' | ⟨p, hp', r, b, e, -⟩
    · exact hks i hi (BarFix.toRet h')
    · obtain rfl := List.mem_singleton.mp hp'
      exact absurd e (by simp)
  have hdst : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange (fb m + BitVec.ofNat 64 16) 8 (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi hq ↦ by
    have := (inRange_iff dstB.noWrap).mp hq
    obtain ⟨j, hj, e⟩ := addr_of_range this.1 this.2
    exact hrt.2.2.2.2.2 l hl i hi (by rw [e]; exact dstS j hj)
  have hmp : MemcpyPre st1.data := by
    refine ⟨ProverX64V3Clmul.Runtime.StackOk.mono hpre.1 (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hrdx, hrdi]
    · exact fun i hi ↦ (dstB.byte i hi).1
    · exact fun i hi ↦ by rw [hsrc i hi]; rfl
    · exact dstB.noWrap
    · rw [hrsi]; exact hknw
    · rw [hrsi]
      exact ProverAsm.Runtime.X64.Reserve.apart_of (P := scratchRet m S) (Q := fun q ↦ ¬ scratchRet m S q) (by decide) (by decide) dstS hks
        fun _ h h' ↦ h' h
    · exact ProverAsm.Runtime.X64.Reserve.apart_of (P := fun q ↦ ¬ scratchRet st1.data S0 q) (Q := scratchRet st1.data S0) (by decide) (by decide)
        (fun i hi ↦ (dstB.byte i hi).2.2) (fun i hi ↦ by
          have h0 := hpre.1.2.1
          rw [scratchRet_nat hpre.1, toNat_add_ofNat _ _ (by omega)]
          omega) fun _ h h' ↦ h h'
  refine Eventually.bind (rt_call (B := copied) (P' := KeyP rt σ m) hO hrt hA hreg hm hpc hS1 hsp hnow hmc ⟨hmp, hpre.1, .of_rt (by call_rule hnow.df) hpre fun q hq ↦ by
      rw [hrdi, hrdx] at hq
      have := (dstB.byte _ hq).2.1
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this⟩
    rfl (res := []) (lim := [(0, 0, 464)]) (clim := [(0, 16, 24)]) (p := 3) (by decide +kernel) (by decide) rfl rfl (by decide +kernel)
    fun st2 ⟨hq, hdf2⟩ ↦ ?_)
    fun st2 ⟨g', hB⟩ ↦ key_ret hp h hS (Closure.closure_spec hp' hge (Nat.le_refl _)) hB
  obtain ⟨hback, hcopy⟩ := rtBack_memcpy hpre hq hdf2 (by rw [hrdx, hrdi]; exact fun i hi ↦ ⟨(dstB.byte i hi).1, (dstB.byte i hi).2.1⟩)
    (by rw [hrdx, hrdi]; exact dstB.noWrap) (by rw [hrdx, hrdi]; exact hdst) (l := dbgProfKey) (by rw [hrdx]; rfl) hsrc
    (by rw [hrdi]; exact fun i hi hs ↦ (dstB.byte i hi).2.2 (BarFix.toRet hs))
  refine ⟨σ, _, hback, fun q hq ↦ ?_, fun hn ↦ ⟨⟨σ, hn⟩, by rwa [hrdi] at hcopy⟩⟩
  rw [hrdx, hrdi] at hq
  obtain ⟨q1, q2⟩ := fb_range hrt.1 hS464 (by decide) hq
  refine ⟨(0, 16, 24), List.mem_singleton_self _, fb m, 472, ?_, q1, q2⟩
  show (entry.regions (g0 m))[0]? = _
  rw [hreg]; rfl

end

end

#guard_axioms envVar_dbg

end ProverAsm.Runtime.X64.EnvLookup.Inner
