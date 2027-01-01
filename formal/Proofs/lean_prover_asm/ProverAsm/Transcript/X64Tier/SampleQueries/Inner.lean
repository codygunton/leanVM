module

public import ProverAsm.Transcript.X64Tier.SampleQueries.Outer

/-!
# `sample_queries_ordered`'s inner loop

`edgeI`: from the inner head one position goes to the block's next word. The run is then at the inner head, at the
outer head after the challenge's last position, or at the return after the last of all. The leaves of the bounds checks
need a bit index above `191`, and the one of `grow_one` needs `R12 = count`: these are dead.
-/

namespace ProverAsm.Transcript.X64Tier.SampleQueries

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Whir.WhirSampleQueriesOrdered
open ProverAsm.Model.Whir.Recursive (window)
open LeanVM.Protocol.Compile LeanVM.Parameters LeanVM.Semantics

set_option Elab.async false

public section

section
variable [Kraken.Labels] {N D : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {d : MachineData}

/-- A byte that a walk from the inner head writes. -/
theorem lim_inner (hl : QNums N m0 g) (hdi : g Reg64.rdi.idx = reg m0 .rdi) (hsi : g Reg64.rsi.idx = reg m0 .rsi)
    (hlt : (g 28).toNat < nOf m0) (h30 : g 30 = g 21 + BitVec.ofNat 64 (8 * (g 28).toNat)) {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)}
    (hlim : lim.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 176)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
      (q.1 == 2 && decide (q.2.2 ≤ 240)) || (q.1 == 4 && decide (q.2.2 ≤ 8))) = true)
    {a : BitVec 64} (ha : InLim (hI.env g d ret) lim a) : Low N m0 a ∨ El (g 21) (g 28).toNat a := by
  have hreg := regions_loop (c := hI.toCut) rfl (g := g) (d := d) (ret := ret)
  have := inLim_num (env := hI.env g d ret) (f := g 17) (o := reg m0 .rdi) (p := reg m0 .rsi) (e := g 30)
    (by rw [hreg]; rfl) (by rw [hreg, hdi]; rfl) (by rw [hreg, hsi]; rfl)
    (by rw [hreg]; intro x hx; cases hx; rfl) hlim ha
  rcases this with h | h | h | ⟨-, h⟩
  · exact .inl (low_of hl (.inl h))
  · exact .inl (low_of hl (.inr (.inl h)))
  · exact .inl (low_of hl (.inr (.inr h)))
  · rw [h30, el_toNat hl hlt] at h
    exact .inr h

/-- **The position's word** at the inner head is the model's. -/
theorem pos_eval {env : Env} (hv : env.vars = g) {f0 : BitVec 64} (hb0 : env.regions[0]? = some (f0, 184)) {c : E}
    (hlb : Limbs env.mem0 (f0 + BitVec.ofNat 64 40) c) (hD : D < 64) {j : Nat} (h32 : g 32 = BitVec.ofNat 64 (j * D))
    (ht : j * D < 192) (h43 : g 43 = BitVec.ofNat 64 (2 ^ D - 1)) :
    posS.eval env = BitVec.ofNat 64 (window c D (2 ^ D) j) := by
  have hk3 : j * D / 64 < 3 := by omega
  have hlm : (limbS.eval env).toNat = 8 * (j * D / 64) := by
    show (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (env.vars 32) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 8)).toNat = _
    rw [hv, h32]
    exact limb_apply _ ht
  have hld : ∀ i < 4, env.load 0 (40 + 8 * i) 8 = ((limbs c).getD i 0).toBitVec := fun i hi ↦ by
    refine NativeRustcProverX64.Transcript.load_word ?_
    rw [Env.base_eq hb0, ← addr_add]
    exact hlb.word hi
  have e1 : (Sym.loadx 0 40 limbS 8).eval env = ((limbs c).getD (j * D / 64) 0).toBitVec := by
    show env.load 0 (40 + (limbS.eval env).toNat) 8 = _
    rw [hlm]
    exact hld _ (by omega)
  have e2 : (Sym.loadx 0 48 limbS 8).eval env = ((limbs c).getD (j * D / 64 + 1) 0).toBitVec := by
    show env.load 0 (48 + (limbS.eval env).toNat) 8 = _
    rw [hlm, show 48 + 8 * (j * D / 64) = 40 + 8 * (j * D / 64 + 1) by omega]
    exact hld _ (by omega)
  show BinOp.apply .and .W64 (TernOp.apply .shrd .W64 ((Sym.loadx 0 40 limbS 8).eval env)
    ((Sym.loadx 0 48 limbS 8).eval env) (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 32))
      (BitVec.ofNat 64 63))) (env.vars 43) = _
  rw [e1, e2, hv, h32, h43]
  exact pos_apply c hD rfl ht

end

section
variable [Host] {k : Nat} {rt : Runtime} {Sm N D : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

/-- **One position**: from the inner head to the inner head, the outer head or the return. -/
theorem edgeI (h : CallPre rt N σ sp pf os ph D m0) (hSm : Sm + frameSize ≤ N) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (OutQ N σ m0) Hh hI (PI rt Sm N σ sp pf D m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt N σ sp pf os ph D m0 st' ∨
      (∃ g', At2 k m0 frameSize (OutQ N σ m0) Hh hI (PI rt Sm N σ sp pf D m0) g' st' (rtRel σ.own) ∧
        (g 28).toNat < (g' 28).toNat ∧ (g' 28).toNat < nOf m0) ∨
      ∃ g', At2 k m0 frameSize (OutQ N σ m0) Hh hO (PO rt Sm N σ sp pf D m0) g' st' (rtRel σ.own) ∧
        (g 28).toNat < (g' 28).toNat ∧ (g' 28).toNat < nOf m0) st := by
  have hN : frameSize ≤ N := by omega
  obtain ⟨hcst, h30, f, out, c, s, j, take, hi, hfs, hlb⟩ := hA.p
  obtain ⟨env, henv⟩ : ∃ env, env = hI.envAt k g st.data := ⟨_, rfl⟩
  have hvars : env.vars = g := by rw [henv]; rfl
  have hreg : (hI.envAt k g st.data).regions = _ := regions_loop (c := hI.toCut) rfl
  rw [← henv] at hreg
  have hm0 : env.mem0 = st.data.dmem := by rw [henv]; rfl
  have hwf : env.WFRo := by rw [henv]; exact hA.wf
  have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
  have hsi : g Reg64.rsi.idx = reg m0 .rsi := hA.fixed.regs .rsi
  have h2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have hl := qnums h hN hcst.mal hcst.ne hA.fixed.base
  have hlt : (g 28).toNat < nOf m0 := hi.pos
  have hn60 := h.n60
  have hd1 := h.d1
  have hd64 := h.d64
  have hbl := hi.bits_lt hd1
  have ht : j * D < 192 := by omega
  have hb0 : env.regions[0]? = some (g 17, 184) := by rw [hreg]; rfl
  have hb1 : env.regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg, hdi]; rfl
  have hb2 : env.regions[2]? = some (reg m0 .rsi, 240) := by rw [hreg, hsi]; rfl
  have hb4 : env.regions[4]? = some (g 30, 8) := by rw [hreg]; rfl
  have e32 : (Sym.var 32).eval env = BitVec.ofNat 64 (j * D) := (congrFun hvars 32).trans hi.bit
  have t32 : ((Sym.var 32).eval env).toNat = j * D := by rw [e32, BitVec.toNat_ofNat]; omega
  have t28 : ((Sym.var 28).eval env).toNat = (g 28).toNat := by rw [← congrFun hvars 28]; rfl
  have t2 : ((Sym.var 2).eval env).toNat = nOf m0 := by
    show (env.vars 2).toNat = _
    rw [hvars, h2]
  have hpos := pos_eval (D := D) hvars hb0 (c := c) (by rw [hm0]; exact hlb) hd64 hi.bit ht hcst.mask
  have hwl := window_lt c D j
  have hwl64 : window c D (2 ^ D) j < 2 ^ 64 := Nat.lt_trans hwl (Nat.pow_lt_pow_right (by decide) hd64)
  have hjt := hi.jlt
  have htk := hi.takeEq
  have hlen := hi.len
  have hol := hi.lt
  have hfuel := hi.fuel
  have hv28 : ((Sym.bin .add .W64 (.var 28) (.lit 1)).eval env).toNat = (g 28).toNat + 1 :=
    succ_eval t28 (by unfold nOf at hlt; omega)
  have h33 : ((Sym.var 33).eval env).toNat = j := by
    show (env.vars 33).toNat = _
    rw [hvars, hi.idx, BitVec.toNat_ofNat]
    unfold nOf at hol hlt
    omega
  have h34 : ((Sym.var 34).eval env).toNat = take := by
    show (env.vars 34).toNat = _
    rw [hvars, hi.lim, BitVec.toNat_ofNat]
    unfold nOf at htk
    omega
  have hv33 : ((Sym.bin .add .W64 (.var 33) (.lit 1)).eval env).toNat = j + 1 :=
    succ_eval h33 (by unfold nOf at htk; omega)
  -- the position in the block, for each leaf
  have hput : ∀ {S : SState} {d' : MachineData}, Match env S d' →
      (∀ t < 8, findWrite 4 t S.mem = some (posS, t)) →
      (∀ a, ¬ (Low N m0 a ∨ El (g 21) (g 28).toNat a) → d'.dmem.get? a = st.data.dmem.get? a) →
      Elems d'.dmem (g 21) (out ++ wins D c (j + 1)) := fun {S d'} hm hw hso ↦ by
    rw [wins_succ]
    refine Elems.snoc ?_ ?_
    · refine hi.el.keep hl (V := fun a ↦ Low N m0 a ∨ El (g 21) (g 28).toNat a) (c := (g 28).toNat) ?_
        (Nat.le_of_lt hlt) hso fun _ h ↦ h
      rw [List.length_append, length_wins]
      exact Nat.le_of_eq hlen
    · have := ProverAsm.Bus.X64.usizeAt_of_bytes (SampleVec.bytes_byteOf
        (hm.bytesAt_write (n := 8) hb4 (o := 0) (by omega) (by simpa only [Nat.zero_add] using hw)))
      rw [hpos, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwl64, h30] at this
      rw [List.length_append, length_wins, hlen]
      simpa using this
  have hsm : ∀ q ∈ out ++ wins D c (j + 1), q < 2 ^ D := small_wins hi.small c (j + 1)
  have hV : ∀ {lim : List (Nat × Nat × Nat)},
      lim.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 176)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
        (q.1 == 2 && decide (q.2.2 ≤ 240)) || (q.1 == 4 && decide (q.2.2 ≤ 8))) = true →
      ∀ a, InLim env lim a → Low N m0 a ∨ El (g 21) (g 28).toNat a := fun hlim a ha ↦ by
    rw [henv] at ha
    exact lim_inner hl hdi hsi hlt h30 hlim ha
  have hnw : (g 21).toNat + 8 * (g 28).toNat + 8 ≤ 2 ^ 64 := by have := hl.b.nw; omega
  have hcov4 : ∀ a, InLim env [(4, 0, 8)] a → El (g 21) (g 28).toNat a := fun a ⟨q, hq, b, sz, hb, ha1, ha2⟩ ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb4] at hb
    cases hb
    rw [h30, el_toNat hl hlt] at ha1 ha2
    unfold El
    simp only at ha1 ha2
    omega
  refine At2.walk hp hA wI ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  rw [← henv]
  refine ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · exfalso
    have := gt_cond (by decide) hc.1
    omega
  · exfalso
    have := gt_cond (by decide) hc.1
    omega
  · -- the last position of all: the return
    have hge := ge_cond hc.1
    rw [hv28, t2] at hge
    have hso := hm.sameOutside_within hwf (lim := limX) (by
      have := ok_wI_ret.1
      simp only [exitOk, Bool.and_eq_true] at this
      exact this.2)
    rw [hm0] at hso
    have hk := hm.kept_ro hwf
    rw [hm0] at hk
    have hso' : ∀ a, ¬ (Low N m0 a ∨ El (g 21) (g 28).toNat a) → st'.data.dmem.get? a = st.data.dmem.get? a :=
      hso.mono (hV (by decide))
    have hel := hput hm ok_wI_ret.2.2.2.2.1 hso'
    have hdf : st'.data.df = st.data.df := by rw [hm.df, henv]; rfl
    have hcst' := hcst.step (g' := g) hl hN hk hdf hso hlt (hV (by decide)) fun _ _ ↦ rfl
    have hfs' := fsAt_none hm hb2 (by rw [hm0]; exact hfs) ok_wI_ret.2.2.2.2.2
    have o0 := hm.bytesAt_write (n := 8) hb1 (o := 0) (by omega) ok_wI_ret.2.1
    have o8 := hm.bytesAt_write (n := 8) hb1 (o := 8) (by omega) ok_wI_ret.2.2.1
    have o16 := hm.bytesAt_write (n := 8) hb1 (o := 16) (by omega) ok_wI_ret.2.2.2.1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at o0
    have en : nS.eval env = reg m0 .rcx := (congrFun hvars 2).trans h2
    have eb : bufS.eval env = g 21 := congrFun hvars 21
    have ex : (nextS.eval env).toNat = nOf m0 := hv28.trans (by omega)
    have u0 := ProverAsm.Bus.X64.usizeAt_of_bytes (SampleVec.bytes_byteOf o0)
    have u8 := ProverAsm.Bus.X64.usizeAt_of_bytes (SampleVec.bytes_byteOf o8)
    have u16 := ProverAsm.Bus.X64.usizeAt_of_bytes (SampleVec.bytes_byteOf o16)
    rw [en] at u0
    rw [eb] at u8
    rw [ex] at u16
    have htake : j + 1 = take := by omega
    rw [henv] at hm hpc
    obtain ⟨h1', h2', hsv, -⟩ := hA.exit hm hpc (lim := limX) ok_wI_ret.1
    exact .done _ (.inl (done_of h hSm h1' h2' (rtPost_saved hsv fun _ h ↦ h) hcst'.mal hcst'.ne
      (f := f) (out := out ++ wins D c (j + 1)) (s := s)
      (by rw [List.length_append, length_wins]; omega) hsm hel (by rw [htake]; exact hi.drv) hfs' u0 u8 u16))
  · -- the challenge's last position: the outer head
    have hlt1 := lt_cond hc.1
    rw [hv28, t2] at hlt1
    have hge := ge_cond hc.2.1
    rw [hv33, h34] at hge
    have htake : j + 1 = take := by omega
    have hso := hm.sameOutside_within hwf (SampleVec.edgeOkF_writes ok_wI_out.1)
    rw [hm0] at hso
    have hk := hm.kept_ro hwf
    rw [hm0] at hk
    have hel := hput hm ok_wI_out.2.2.1 (hso.mono (hV (by decide)))
    have hdf : st'.data.df = st.data.df := by rw [hm.df, henv]; rfl
    have hfs' := fsAt_none hm hb2 (by rw [hm0]; exact hfs) ok_wI_out.2.2.2
    obtain ⟨g', hg'⟩ : ∃ g', g' = gOf σO env := ⟨_, rfl⟩
    have hkeep : ∀ i, i ≠ 28 → g' i = g i := fun i hi ↦ by
      rw [hg', SampleVec.gOf_keep (by simp [σO, Ne.symm hi]), hvars]
    have h28 : (g' 28).toNat = (g 28).toNat + 1 := by rw [hg']; exact hv28
    have h21 := hkeep 21 (by decide)
    have hcst' := hcst.step hl hN hk hdf hso hlt (hV (by decide)) (g' := g') fun i hi ↦ hkeep i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega)
    have hl' : QNums N m0 g' :=
      ⟨hl.pre, by rw [h21]; exact hl.b, by rw [hkeep 17 (by decide)]; exact hl.f, hl.s, hl.fN⟩
    have hbd := fun ret ↦ bounds_align h (c := hO) (d := st'.data) (ret := ret) rfl rfl hl'
    have hHh : ∀ a, Hh g a ∨ El (g 21) (g 28).toNat a → Hh g' a := fun a ha ↦ hh_next h21 h28 hnw ha
    have hfin : PO rt Sm N σ sp pf D m0 g' st'.data := by
      refine ⟨hcst', f, out ++ wins D c (j + 1), s, ⟨?_, ?_, ?_, hsm, by rw [h21]; exact hel,
        by rw [htake]; exact hi.drv⟩, hfs'⟩ <;> rw [List.length_append, length_wins] <;> omega
    refine .done _ (.inr (.inr ⟨g', ?_, by omega, by omega⟩))
    subst hg' henv
    exact hA.nextF (H' := Hh) (P' := PO rt Sm N σ sp pf D m0) (B := hO) hm hpc ok_wI_out.1
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (hbd _)
      (fun a ha ↦ by
        rcases ha with ha | ha
        · rcases inLim_limP ha with ha | ha
          · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wI_out.2.1 ha)
          · exact .inr (hHh a (.inr (hcov4 a ha)))
        · exact .inr (hHh a (.inl ha))) hfin
  · -- one more position of the challenge: the inner head
    have hlt1 := lt_cond hc.1
    rw [hv33, h34] at hlt1
    have hso := hm.sameOutside_within hwf (SampleVec.edgeOkF_writes ok_wI.1)
    rw [hm0] at hso
    have hk := hm.kept_ro hwf
    rw [hm0] at hk
    have hel := hput hm ok_wI.2.2.1 (hso.mono (hV (by decide)))
    have hdf : st'.data.df = st.data.df := by rw [hm.df, henv]; rfl
    have hfs' := fsAt_none hm hb2 (by rw [hm0]; exact hfs) ok_wI.2.2.2.2
    have hlb' : Limbs st'.data.dmem (g 17 + BitVec.ofNat 64 40) c := fun t ht' ↦ by
      have ht4 : t < 32 := by rw [length_limbs] at ht'; exact ht'
      rw [addr_add, hm.mem 0 _ 184 hb0 (40 + t) (by omega)]
      unfold memByte
      rw [ok_wI.2.2.2.1 t ht4]
      dsimp only
      rw [hm0, ← addr_add]
      exact hlb t ht'
    obtain ⟨g', hg'⟩ : ∃ g', g' = gOf σI env := ⟨_, rfl⟩
    have hkeep : ∀ i, i ≠ 28 → i ≠ 30 → i ≠ 32 → i ≠ 33 → g' i = g i := fun i h1 h2 h3 h4 ↦ by
      rw [hg', SampleVec.gOf_keep (by simp [σI, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]), hvars]
    have h28 : (g' 28).toNat = (g 28).toNat + 1 := by rw [hg']; exact hv28
    have h21 := hkeep 21 (by decide) (by decide) (by decide) (by decide)
    have h17 := hkeep 17 (by decide) (by decide) (by decide) (by decide)
    have h30' : g' 30 = g' 21 + BitVec.ofNat 64 (8 * (g' 28).toNat) := by
      have e : g' 30 = BinOp.apply .add .W64 (env.vars 21) (BinOp.apply .mul .W64 (g' 28) (BitVec.ofNat 64 8)) := by
        rw [hg']; rfl
      rw [e, hvars, h21]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.mul_comm, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h32' : g' 32 = BitVec.ofNat 64 ((j + 1) * D) := by
      have e : g' 32 = BinOp.apply .add .W64 (env.vars 42) (env.vars 32) := by rw [hg']; rfl
      rw [e, hvars, hcst.bits, hi.bit]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, Nat.succ_mul, Nat.add_comm]
    have h33' : g' 33 = BitVec.ofNat 64 (j + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [hg']
      refine hv33.trans ?_
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      unfold nOf at htk
      omega
    have h34' : g' 34 = BitVec.ofNat 64 take := by
      rw [hkeep 34 (by decide) (by decide) (by decide) (by decide)]
      exact hi.lim
    have hcst' := hcst.step hl hN hk hdf hso hlt (hV (by decide)) (g' := g') fun i hi ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      exact hkeep i (by omega) (by omega) (by omega) (by omega)
    have hfin : PI rt Sm N σ sp pf D m0 g' st'.data :=
      ⟨hcst', h30', f, out, c, s, j + 1, take,
        ⟨htk, hol, hlt1, by omega, h32', h33', h34', hfuel, hi.small, by rw [h21]; exact hel, hi.drv⟩, hfs',
        by rw [h17]; exact hlb'⟩
    have hnext := hfin.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.pos
    have hbl' : (j + 1) * D < 192 := by
      have h3 := (Nat.le_div_iff_mul_le hd1).mp (show j + 1 + 1 ≤ 192 / D by omega)
      rw [Nat.succ_mul (j + 1) D] at h3
      omega
    have hrdi' : g' Reg64.rdi.idx = reg m0 .rdi := by
      rw [hkeep _ (by decide) (by decide) (by decide) (by decide)]; exact hdi
    have hrsi' : g' Reg64.rsi.idx = reg m0 .rsi := by
      rw [hkeep _ (by decide) (by decide) (by decide) (by decide)]; exact hsi
    have hfr := elem_fresh h hN hcst'.mal hcst'.ne hcst'.lab (by rw [h17]; exact hA.fixed.base) hrdi' hrsi'
      (c := (g' 28).toNat) hnext h30'
    have hal := fun d ret ↦ alias_inner (g := g') (d := d) (ret := ret) h30'
    have hbd := fun d ret ↦ bounds_inner (g := g') (d := d) (ret := ret) hbl' h32'
    have hHh : ∀ a, Hh g a ∨ El (g 21) (g 28).toNat a → Hh g' a := fun a ha ↦ hh_next h21 h28 hnw ha
    refine .done _ (.inr (.inl ⟨g', ?_, by omega, hnext⟩))
    subst hg' henv
    exact hA.nextF (H' := Hh) (P' := PI rt Sm N σ sp pf D m0) (B := hI) hm hpc ok_wI.1 hfr (hal _ _) (hbd _ _)
      (fun a ha ↦ by
        rcases ha with ha | ha
        · rcases inLim_limP ha with ha | ha
          · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wI.2.1 ha)
          · exact .inr (hHh a (.inr (hcov4 a ha)))
        · exact .inr (hHh a (.inl ha))) hfin
  · -- `grow_one`: dead, as `R12 < count`
    exfalso
    have := eq_cond hc.1
    have := congrArg BitVec.toNat this
    rw [t28, t2] at this
    omega

end

end

end ProverAsm.Transcript.X64Tier.SampleQueries
