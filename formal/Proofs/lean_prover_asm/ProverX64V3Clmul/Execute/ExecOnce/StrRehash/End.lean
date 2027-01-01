module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.State
public import ProverAsm.Runtime.X64.CallRule
-- The walks' states, whose registers and writes the proofs read.
import all ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Walks
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The names' `reserve_rehash`: the end

`at177`: the header gets the new table (`Hdr`). `end_free`: the old block goes to `free`. `end_ret`: there is no old block, so the function
returns without the call.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.StrRehash

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.HashSet.Rehash (Pow add_sub_ofNat Fulls Specials GrpAt msk msk_specials nlo_fulls full_le al16_ok al0 and_eval and_ofNat)
open ProverAsm.Runtime.Topo (eq64)
open ProverAsm.Runtime.Hrk (word_written load_word inRange_at apart_of_off inRange_off)
open ProverX64V3Clmul.Execute.CapFn (add64 sub64 ofNat_self eq_ofNat toNat_lt64)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob
open ProverX64V3Clmul.Execute.ExecuteFoldClosure0
open ProverAsm.Runtime.Topo.HashSet.Rehash (old_off no_wrap block_pow)
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_add_of_lt)

@[expose] public section

/-- **The map's 32 bytes and its new block**, in memory `d`. -/
structure Hdr (N : BitVec 64 → Prop) (m0 : MachineData) (nb : BitVec 64) (b : Nat) (u : Tab) (d : DataMem) : Prop where
  w0 : WordAt d (reg m0 .rdi) 8 (nb + BitVec.ofNat 64 (24 * b)).toNat
  w8 : WordAt d (reg m0 .rdi + 8#64) 8 u.mask
  w16 : WordAt d (reg m0 .rdi + 16#64) 8 u.growth
  w24 : WordAt d (reg m0 .rdi + 24#64) 8 u.items
  mapped : Mapped d nb (25 * b + 16)
  mem : TabAt N d nb b u

/-- The environment of the end's walk: it writes the header. -/
abbrev envE [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env := wenv 128 m0 [(reg m0 .rdi, 32)] [(gotAddr "free", 8)] m ret

end

public section

theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ ([] : List Reg64) ∨ r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [pu]

section
variable [Kraken.Labels] {S : Nat} {N R W : BitVec 64 → Prop} {ctrl nb : BitVec 64} {t u : Tab} {mp : String → Option Nat}
  {m0 m m1 : MachineData} {b : Nat} {d d' : DataMem}

omit [Kraken.Labels] in
theorem Hdr.agree (h : Hdr N m0 nb b u d) (hh : ∀ j < 32, d'.get? (reg m0 .rdi + BitVec.ofNat 64 j) = d.get? (reg m0 .rdi + BitVec.ofNat 64 j))
    (hb : ∀ o < 25 * b + 16, d'.get? (nb + BitVec.ofNat 64 o) = d.get? (nb + BitVec.ofNat 64 o)) (hN : ∀ q, N q → d'.get? q = d.get? q) :
    Hdr N m0 nb b u d' where
  w0 := h.w0.of_agree fun i hi ↦ hh i (by omega)
  w8 := h.w8.of_agree fun i hi ↦ by
    rw [show reg m0 .rdi + 8#64 + BitVec.ofNat 64 i = reg m0 .rdi + BitVec.ofNat 64 (8 + i) from addr_add _ 8 i]
    exact hh _ (by omega)
  w16 := h.w16.of_agree fun i hi ↦ by
    rw [show reg m0 .rdi + 16#64 + BitVec.ofNat 64 i = reg m0 .rdi + BitVec.ofNat 64 (16 + i) from addr_add _ 16 i]
    exact hh _ (by omega)
  w24 := h.w24.of_agree fun i hi ↦ by
    rw [show reg m0 .rdi + 24#64 + BitVec.ofNat 64 i = reg m0 .rdi + BitVec.ofNat 64 (24 + i) from addr_add _ 24 i]
    exact hh _ (by omega)
  mapped o ho := by
    rw [hb o ho]
    exact h.mapped o ho
  mem := h.mem.agree hb hN

/-- **The postcondition**, from the header and the new block. -/
theorem post_of (hn : New S R W ctrl t m0 nb b) (h : Done S N R W ctrl t mp m0 nb b u m) (hd : Hdr N m0 nb b u m1.dmem) (hdf : m1.df = false) :
    RehashPost N mp m0 [tabBlk nb b] m1 := by
  obtain ⟨x, hx, hx0⟩ := hn.pow.four
  have hm := h.mask_eq
  have htop := hn.top
  have h1 := h.total
  have h2 := h.items
  have h3 := hn.cap
  have h4 := h.rep.growth
  have ha := hn.align
  refine ⟨hdf, nb + BitVec.ofNat 64 (24 * b), u, ?_, hd.mem.table (by omega) rfl hd.w0 hd.w8 hd.w16 hd.w24 ?_, h.rep, by omega, ?_, by omega, ?_⟩
  · rw [hm, block_pow hn.pow, BitVec.add_sub_cancel]
  · rw [toNat_add_of_lt (by omega)]
    omega
  · show u.count (some ctrlDeleted) = 0
    rw [hm] at h4
    omega
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨hn.ne, by simp only; omega, hd.mapped, hn.noWrap, htop⟩

/-- **The end's state** under a change of bytes that the function does not hold. -/
theorem Done.agree (he : Ent S N ctrl t mp R W m0) (hn : New S R W ctrl t m0 nb b) (hS : 128 ≤ S)
    (h : Done S N R W ctrl t mp m0 nb b u m)
    (hd : ∀ q, AllocRd S R W m0 (tabBlk nb b :: oldBlk ctrl t) q → d'.get? q = m.dmem.get? q) :
    Done S N R W ctrl t mp m0 nb b u { m with dmem := d' } := by
  have hstk : ∀ q, scratchRet m0 S q → d'.get? q = m.dmem.get? q := fun q hq ↦ hd q (allocRd_stk hq)
  have hnb : ∀ o < 25 * b + 16, d'.get? (nb + BitVec.ofNat 64 o) = m.dmem.get? (nb + BitVec.ofNat 64 o) := fun o ho ↦
    hd _ (.inr (.inr (.inr (.inr ⟨_, List.mem_cons_self, inRange_at hn.noWrap ho⟩))))
  have hf := h.mid.base.frm
  have hex : aboveOk 8 128 (exD t m0 b) pu = true := rfl
  refine ⟨⟨⟨⟨⟨hf.fm.rsp, fun q hq ↦ (hf.fm.saved q hq).of_agree fun i hi ↦ ?_, fun _ h ↦ (nomatch h), hf.fm.df⟩, fun q hq ↦ ?_⟩,
    fun q hq h1 ↦ (hd q ?_).trans (h.mid.base.same q hq h1)⟩, fun o ho ↦ ?_, h.mid.mem.agree hnb fun q hq ↦ hd q (.inl (he.names q hq))⟩,
    h.rep, h.mask_eq, h.items, h.total, h.rdi, h.rsi, h.rax, h.r15⟩
  · obtain ⟨h1, h2⟩ := above hex hq
    rw [addr_add]
    exact hstk _ (frame_scr he.stack hS (by omega))
  · rw [hstk q hq]
    exact hf.stk q hq
  · exact hq.imp id fun h ↦ h.imp id fun h ↦ h.imp id fun h ↦ h.imp id fun ⟨x, hx, hq⟩ ↦ ⟨x, List.mem_cons_of_mem _ hx, hq⟩
  · rw [show ({ m with dmem := d' } : MachineData).dmem = d' from rfl, hnb o ho]
    exact h.mid.mapped o ho

/-- The header is off a GOT slot. -/
theorem hdr_got (he : Ent S N ctrl t mp R W m0) {l : Label} (hl : l ∈ runtimeSyms) (hne : l ≠ "__tls_get_addr") :
    Apart (reg m0 .rdi) 32 (gotAddr l) 8 :=
  apart_of_off (by decide) (by decide) he.noWrap (he.got l hl hne).2.1 fun i hi hq ↦ by
    obtain ⟨j, hj, e⟩ := inRange_off hq
    refine (he.sep _ (pre_hdr he hi)).2 l hl j hj ?_
    rw [← e]
    unfold InRange
    rw [BitVec.sub_self]
    decide

/-- The size of the old block, in the end's environment. -/
theorem end_off (he : Ent S N ctrl t mp R W m0) (h0 : t.mask ≠ 0) {ret : BitVec 64}
    (h15 : (reg m .r15).toNat = t.mask) : ((Sym.bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.reg .r15)
      (.bin .mul .W64 (.reg .r15) (.lit 2))) (.lit 8)) (.lit 39)) (.lit 18446744073709551600)).eval (envE m0 m ret)).toNat =
      24 * (t.mask + 1) := by
  obtain ⟨q, hq, -⟩ := (pre_pow he h0).four
  have := pre_mask_lt he
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  exact old_off h15 (by omega) hq

/-- **The header's words**, as the end's walk writes them. -/
theorem end_hdr (he : Ent S N ctrl t mp R W m0) (hn : New S R W ctrl t m0 nb b) (hS : 128 ≤ S)
    (h : Done S N R W ctrl t mp m0 nb b u m) {ret : BitVec 64} {S1 : SState} (hm : Match (envE m0 m ret) S1 m1)
    (hk : Kept m.dmem m1.dmem) (hs : SameOutside m.dmem m1.dmem (InLim (envE m0 m ret) [(0, 0, 8), (1, 0, 24)]))
    (hoff : OffWs S m0 [(reg m0 .rdi, 32)] m.dmem m1.dmem) (f0 : ∀ i < 8, findWrite 1 (0 + i) S1.mem = some (.reg .rsi, i))
    (f8 : ∀ i < 8, findWrite 1 (8 + i) S1.mem = some (.reg .rax, i))
    (f16 : ∀ i < 8, findWrite 1 (16 + i) S1.mem = some (.bin .sub .W64 (.load 0 32 8) (.load 0 16 8), i)) : Hdr N m0 nb b u m1.dmem := by
  have hble := hn.le
  have hcl := RawTable.capOf_lt (b - 1)
  have hmask := h.mask_eq
  have htot := h.total
  have hit := h.items
  have hnw := he.noWrap
  have hlt : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ Nat.lt_of_lt_of_eq x.isLt (by decide)
  have w0 := word_written hm (r := 1) (o := 0) (n := 8) (b := reg m0 .rdi) (sz := 32) rfl (by decide) f0 (hlt _)
  have w8 := word_written hm (r := 1) (o := 8) (n := 8) (b := reg m0 .rdi) (sz := 32) rfl (by decide) f8 (hlt _)
  have w16 := word_written hm (r := 1) (o := 16) (n := 8) (b := reg m0 .rdi) (sz := 32) rfl (by decide) f16 (hlt _)
  rw [show (Sym.reg .rsi).eval (envE m0 m ret) = _ from h.rsi, show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _] at w0
  rw [show (Sym.reg .rax).eval (envE m0 m ret) = _ from h.rax, toNat_lt64 (by omega), ← hmask] at w8
  have l32 : (Sym.load 0 32 8).eval (envE m0 m ret) = BitVec.ofNat 64 (capOf (b - 1)) :=
    h.mid.base.frm.fm.load (List.mem_append_left _ (by simp [exD]))
  have l16 : (Sym.load 0 16 8).eval (envE m0 m ret) = BitVec.ofNat 64 t.items :=
    h.mid.base.frm.fm.load (List.mem_append_left _ (by simp [exD]))
  rw [show (Sym.bin .sub .W64 (.load 0 32 8) (.load 0 16 8)).eval (envE m0 m ret) = _ from sub64, l32, l16,
    ProverX64V3Clmul.Execute.CapFn.toNat_sub_le (by rw [toNat_lt64 (by omega), toNat_lt64 (by omega)]; omega), toNat_lt64 (by omega),
    toNat_lt64 (by omega), show capOf (b - 1) - t.items = u.growth by omega] at w16
  have hW : ∀ q, InRange (reg m0 .rdi) 32 q → AllocRd S R W m0 (oldBlk ctrl t) q := fun q hq ↦ .inr (.inl (he.wr q hq))
  refine ⟨w0, w8, w16, ?_, fun o ho ↦ hk _ (h.mid.mapped o ho), h.mid.mem.agree (fun o ho ↦ hoff _ (hn.safe ho) fun w hw hq ↦ ?_)
    fun q hq ↦ hoff q (pre_off he (.inl (he.names q hq))) fun w hw hq' ↦ ?_⟩
  · -- The count stays.
    rw [hit]
    refine (he.tbl.items : WordAt m0.dmem (reg m0 .rdi + 24#64) 8 t.items).of_agree fun i hi ↦ ?_
    rw [show reg m0 .rdi + 24#64 + BitVec.ofNat 64 i = reg m0 .rdi + BitVec.ofNat 64 (24 + i) from addr_add _ 24 i]
    have hj := pre_hdr he (j := 24 + i) (by omega)
    refine (hs _ fun hp ↦ ?_).trans (h.mid.base.at he (.inr (.inl hj)))
    have ha : (reg m0 .rdi + BitVec.ofNat 64 (24 + i)).toNat = (reg m0 .rdi).toNat + (24 + i) :=
      toNat_add_of_lt (by unfold NoWrap at hnw; omega)
    obtain ⟨q, hq, x, sz, hx, h3, h4⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hx' : some (fr 128 m0, 128 + 8) = some (x, sz) := hx
      cases hx'
      refine pre_off he (.inr (.inl hj)) ?_
      have h5 := he.stack.1
      have h6 := he.stack.2.1
      rw [fr_toNat he.stack hS] at h3 h4
      rw [scratchRet_iff h5 h6]
      simp only at h3 h4
      omega
    · have hx' : some (reg m0 .rdi, 32) = some (x, sz) := hx
      cases hx'
      simp only at h4
      omega
  · rw [List.mem_singleton] at hw
    subst hw
    exact hn.off _ (inRange_at hn.noWrap ho) (hW _ hq)
  · rw [List.mem_singleton] at hw
    subst hw
    exact (he.sep q (he.wr q hq')).1 (he.names q hq)

end

section
variable [Host] {rt : Runtime} {S j k' : Nat} {tb : BitVec 64} {N R W : BitVec 64 → Prop} {ctrl nb : BitVec 64} {t u : Tab}
  {mp : String → Option Nat} {m0 : MachineData} {b : Nat} {stop : MachineState → Prop} {st : MachineState}

/-- **The header gets the new table**: the function returns, or calls `free` for the old block. -/
theorem at177 (hp : NativeRustcX64.Placed code k') (he : Ent S N ctrl t mp R W m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) (h : Done S N R W ctrl t mp m0 nb b u st.data) (hpc : st.pc = Host.addrOf (k' + 177))
    (ret : t.mask = 0 → ∀ st1, End N mp m0 [tabBlk nb b] st1 → Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1)
    (fre : t.mask ≠ 0 → ∀ st1, Frm S 128 0 [] pu m0 st1.data → st1.pc = Kraken.label! "free" → retOf st1.data = Host.addrOf (k' + 195) →
      reg st1.data .rdi = oldAt ctrl t → Hdr N m0 nb b u st1.data.dmem → Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st1) :
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st := by
  have hf := h.mid.base.frm
  have hmask := pre_mask_lt he
  obtain ⟨hg, hkn⟩ := gotRng (S := S) (R := R) (W := W) (bs := tabBlk nb b :: oldBlk ctrl t) (l := "free") (by decide) (by decide)
    (he.got "free" (by decide) (by decide)) fun q hq ↦ h.mid.base.at he (.inr (.inr (.inl hq)))
  have hw : Rng S m0 st.data (AllocWr S W m0 (tabBlk nb b :: oldBlk ctrl t)) (reg m0 .rdi, 32) :=
    (Rng.of (r := (reg m0 .rdi, 32)) (A := W) (Nat.succ_pos _) (fun i hi ↦ by
      rw [h.mid.base.at he (.inr (.inl (pre_hdr he hi)))]
      exact (he.own _ (.inr (pre_hdr he hi))).1) he.noWrap he.wr fun q hq ↦ pre_off he (.inr (.inl hq))).mono fun _ h ↦ .inl h
  have h15 : (reg st.data .r15).toNat = t.mask := by rw [h.r15, toNat_lt64 (by omega)]
  refine goWalk (Ws := [(reg m0 .rdi, 32)]) (Rs := [(gotAddr "free", 8)]) (j := 195) hp w177 he.stack hS hf.stk
    (fun w hw' ↦ by rw [List.mem_singleton] at hw'; rw [hw']; exact hw) (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hg)
    (List.pairwise_singleton _ _) (fun w hw r hr ↦ by
      rw [List.mem_singleton] at hw hr
      subst hw hr
      exact hdr_got he (by decide) (by decide)) hpc (by decide +kernel) rfl ⟨rfl, rfl, rfl, trivial⟩ ⟨hf.fm.rsp, trivial⟩ ⟨rfl, trivial⟩
    (fun w hw i hi ↦ by rw [List.mem_singleton] at hw; subst hw; exact hkn i hi)
    ⟨al0 rfl (hf.fm.load (List.mem_append_left _ (by simp [exD]))), trivial⟩ trivial [(0, 0, 8), (1, 0, 24)] (b := 8) (by decide +kernel)
    rfl (by decide) fun lf hlf st1 hh hk hs hoff ↦ ?_
  have hwin : ∀ w ∈ [((reg m0 .rdi, 32) : BitVec 64 × Nat)], Win S m0 st.data w := fun w hw' ↦ by
    rw [List.mem_singleton] at hw'
    rw [hw']
    exact hw.win
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := hh
    have hd := end_hdr he hn hS h hm hk hs hoff (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨h1, h2, h3, h4⟩ := hf.fm.back hm rfl (by decide +kernel) rfl saved_all hpc1
    have hf1 := (hf.sub (ex' := []) fun _ h ↦ nomatch h).next (Ws := [(reg m0 .rdi, 32)]) he.stack hS hwin hm hk hs (b := 8) rfl rfl
      (d' := 136) rfl
    exact ret (h15.symm.trans (congrArg BitVec.toNat (zero64 hc.1))) st1 ⟨h1, h2, h3, post_of hn h hd h4, hf1.retSame he.stack hS⟩
  have hne : ∀ {S1 : SState} (_ : Match (envE m0 st.data (Host.addrOf (k' + 195)).toBitVec) S1 st1.data),
      (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)).eval (envE m0 st.data (Host.addrOf (k' + 195)).toBitVec) = false →
        t.mask ≠ 0 := fun _ hc h0 ↦ ne64 hc (BitVec.eq_of_toNat_eq (h15.trans h0))
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- A block of 0 bytes: dead.
    obtain ⟨hm, hc, hpc1⟩ := hh
    have h0 := hne hm hc.2.1
    have h1 := congrArg BitVec.toNat (add64.symm.trans (of_decide_eq_true (eq64.symm.trans hc.1)))
    rw [BitVec.toNat_add, end_off he h0 h15, show ((Sym.reg .r15).eval (envE m0 st.data (Host.addrOf (k' + 195)).toBitVec)).toNat = t.mask from h15] at h1
    exact (no_wrap (by omega) (show ¬ (BitVec.ofNat 64 18446744073709551599).toNat < 25 * 2 ^ 59 by decide) h1).elim
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := hh
    have h0 := hne hm hc.2.1
    have hd := end_hdr he hn hS h hm hk hs hoff (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hf1 := (hf.sub (ex' := []) fun _ h ↦ nomatch h).next (Ws := [(reg m0 .rdi, 32)]) he.stack hS hwin hm hk hs (b := 8) rfl rfl (d' := 0) rfl
    refine fre h0 st1 hf1 hpc1.1 hpc1.2 ?_ hd
    have e : (Sym.reg .rdi).eval (envE m0 st.data (Host.addrOf (k' + 195)).toBitVec) = ctrl := h.rdi
    refine (hm.regs .rdi _ rfl).trans (sub64.trans ?_)
    rw [e]
    refine congrArg (ctrl - ·) (BitVec.eq_of_toNat_eq ?_)
    rw [end_off he h0 h15, toNat_lt64 (by omega)]

/-- **The end without an old block**: one segment end is left over. -/
theorem end_ret (hp : NativeRustcX64.Placed code k') (he : Ent S N ctrl t mp R W m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b) (h : Done S N R W ctrl t mp m0 nb b u st.data) (hpc : st.pc = Host.addrOf (k' + 177)) (h0 : t.mask = 0) :
    Go rt S tb N R W mp m0 stop 1 (tabBlk nb b :: oldBlk ctrl t) st := by
  have hb0 : oldBlk ctrl t = [] := by rw [oldBlk, HashTable.block, ite_eq_left h0]
  refine AllocGo.pad (k := 0) 1 st fun d' hd ↦ ⟨trivial, ?_⟩
  refine at177 hp he hS hn (h.agree he hn hS hd) hpc (fun _ st1 h1 ↦ ?_) fun h1 ↦ absurd h0 h1
  rw [hb0]
  exact goEnd h1

/-- **The old block goes back to `free`.** -/
theorem end_free (hp : NativeRustcX64.Placed code k') (he : Ent S N ctrl t mp R W m0) (hS : 128 + rt.budget ≤ S)
    (hn : New S R W ctrl t m0 nb b) (h : Done S N R W ctrl t mp m0 nb b u st.data) (hpc : st.pc = Host.addrOf (k' + 177)) (h0 : t.mask ≠ 0) :
    Go rt S tb N R W mp m0 stop 1 (tabBlk nb b :: oldBlk ctrl t) st := by
  have hS' : 128 ≤ S := by omega
  have hap := hn.apart he h0
  refine at177 hp he hS' hn h hpc (fun h1 ↦ absurd h1 h0) fun _ st1 hf1 hpc1 hret hdi hd ↦ ?_
  have hne : tabBlk nb b ≠ tabBlk (oldAt ctrl t) (t.mask + 1) := fun e ↦ by
    have e1 : nb = oldAt ctrl t := congrArg Prod.fst e
    rw [← e1] at hap
    unfold Apart at hap
    omega
  rw [pre_blk he h0]
  have her : [tabBlk nb b, tabBlk (oldAt ctrl t) (t.mask + 1)].erase (tabBlk (oldAt ctrl t) (t.mask + 1)) = [tabBlk nb b] := by
    rw [List.erase_cons_tail (by simpa using hne), List.erase_cons_head]
  refine goFree (S' := rt.budget) hf1 he.stack (Nat.le_refl _) hS (by call_rule hf1.fm.df) rfl hpc1 (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hdi
    fun st2 hpc2 hf2 _ hsame ↦ ?_
  rw [her] at hsame ⊢
  have hd2 : Hdr N m0 nb b u st2.data.dmem := hd.agree
    (fun j hj ↦ hsame _ (.inr (.inl (pre_hdr he hj))) (pre_off he (.inr (.inl (pre_hdr he hj)))))
    (fun o ho ↦ hsame _ (.inr (.inr (.inr (.inr ⟨_, List.mem_singleton_self _, inRange_at hn.noWrap ho⟩)))) (hn.safe ho))
    fun q hq ↦ hsame q (.inl (he.names q hq)) (pre_off he (.inl (he.names q hq)))
  refine goWalk (Ws := []) (Rs := []) (j := 0) hp w195 he.stack hS' hf2.stk (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) .nil
    (fun _ h ↦ nomatch h) (hpc2.trans hret) (by decide +kernel) rfl ⟨rfl, trivial⟩ ⟨hf2.fm.rsp, trivial⟩ trivial (fun _ h ↦ nomatch h)
    trivial trivial [] (b := 8) (by decide +kernel) rfl (by decide) fun lf hlf st3 hh hk hs hoff ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨h1, h2, h3, h4⟩ := hf2.fm.back hh.1 rfl (by decide +kernel) rfl saved_all hh.2.2
  have hq : ∀ q, st3.data.dmem.get? q = st2.data.dmem.get? q := fun q ↦ hs q fun ⟨_, h, _⟩ ↦ nomatch h
  exact goEnd ⟨h1, h2, h3, post_of hn h (hd2.agree (fun _ _ ↦ hq _) (fun _ _ ↦ hq _) fun _ _ ↦ hq _) h4,
    fun i hi ↦ (hq _).trans (hf2.retSame he.stack hS' i hi)⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
