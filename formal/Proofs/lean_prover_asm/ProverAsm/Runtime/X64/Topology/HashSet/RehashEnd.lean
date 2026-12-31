module

public import ProverAsm.Runtime.X64.Topology.HashSet.RehashState
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.HashSet.RehashWalks

/-!
# `reserve_rehash`: its end

From directive `386`, with every string moved: the header is given the new table, the old block goes back to `free`,
and the function returns. `post_of` makes the contract's postcondition of the final memory; `Done` is the state at
`386`.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Rehash

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt scratch_iff scratchRet_iff stackOk_mapped not_isNone_of_isSome)
open ProverX64V3Clmul.Std.MakeHasherClosure0 (code jumpTargets)

@[expose] public section

/-- **The state at `386`**: the new table holds every string; the registers the end reads. -/
structure Done [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (ctrl : BitVec 64) (t : SetTab)
    (m0 : MachineData) (σ : RtState) (nb : BitVec 64) (b : Nat) (u : SetTab) (l : List Str) (m : MachineData) :
    Prop where
  mid : Mid rt S σ0 R ctrl t m0 σ nb b [] 8 u l m
  room : Room t nb b
  all : l.Perm (setStrs t)
  r12 : reg m .r12 = nb + BitVec.ofNat 64 (24 * b)
  r8 : reg m .r8 = BitVec.ofNat 64 (b - 1)
  r9 : reg m .r9 = BitVec.ofNat 64 t.mask
  rdi : reg m .rdi = ctrl
  r14 : reg m .r14 = BitVec.ofNat 64 (capOf (b - 1))
  rax : reg m .rax = BitVec.ofNat 64 t.items
  r15 : reg m .r15 = reg m0 .rdi

end

public section

theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ ([] : List Reg64) ∨ r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [pu]

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {ctrl : BitVec 64} {t : SetTab}
  {m0 m m1 m2 : MachineData} {R L : List Blk} {ex : List (Nat × BitVec 64)} {d : Nat} {nb : BitVec 64} {b : Nat}
  {u : SetTab} {l : List Str}

/-- **The contract's postcondition**, from the header's words and the new block. -/
theorem post_of (hr : Room t nb b) (ht : SetOk t)
    (e : Eff rt S σ0 σ (InRange (reg m0 .rdi) 32) (setBlk ctrl t) [tabBlk nb b] m0 m) (hn : NoWrap nb (25 * b + 16))
    (hm : TabMem m.dmem nb b u) (hf : Filled (b - 1) u l) (hl : l.Perm (setStrs t))
    (w0 : WordAt m.dmem (reg m0 .rdi) 8 (nb + BitVec.ofNat 64 (24 * b)).toNat)
    (w8 : WordAt m.dmem (reg m0 .rdi + 8#64) 8 (b - 1))
    (w16 : WordAt m.dmem (reg m0 .rdi + 16#64) 8 (capOf (b - 1) - t.items))
    (w24 : WordAt m.dmem (reg m0 .rdi + 24#64) 8 t.items) : SetRehashPost rt S σ0 ctrl t m0 m := by
  obtain ⟨q, hq, h0⟩ := hr.pow.four
  have hc := hr.cap
  have hll : l.length = t.items := by rw [hl.length_eq, ht.items, count_none_length]
  have hu : u.mask = b - 1 := hf.mask_eq
  have ha := hr.align
  unfold NoWrap at hn
  refine ⟨σ, nb + BitVec.ofNat 64 (24 * b), { u with items := l.length, growth := capOf (b - 1) - l.length }, ?_, ?_,
    hf.setOk (by omega) (by omega), show 1 ≤ capOf (b - 1) - l.length by omega, hf.strs.trans hl⟩
  · rw [show setBlk (nb + BitVec.ofNat 64 (24 * b))
      ({ u with items := l.length, growth := capOf (b - 1) - l.length } : SetTab) = [tabBlk nb b] from by
        show HashTable.block 24 _ u.mask = _
        rw [hu, block_pow hr.pow, BitVec.add_sub_cancel]]
    exact e
  · refine ⟨w0, ?_, ?_, ?_, ?_, fun j hj ↦ ?_, fun i hi hfl ↦ ?_⟩
    · show WordAt m.dmem _ 8 u.mask
      rw [hu]
      exact w8
    · show WordAt m.dmem _ 8 (capOf (b - 1) - l.length)
      rw [hll]
      exact w16
    · show WordAt m.dmem _ 8 l.length
      rw [hll]
      exact w24
    · rw [toNat_add_of_lt (by omega)]
      omega
    · have hj' : j < b + 15 := by
        have : j < u.mask + 16 := hj
        omega
      rw [addr_add]
      exact hm.ctrlB j hj'
    · have hi' : i < b := by
        have : i ≤ u.mask := hi
        omega
      rw [bucket_base hi']
      exact hm.elems i hi' hfl

/-- The blocks a function holds, in another order. -/
theorem _root_.ProverAsm.Runtime.Topo.Body.perm {W : BitVec 64 → Prop} {tk L' : List Blk}
    (h : Body rt σ0 tk W R m0 σ L m) (hp : L.Perm L') : Body rt σ0 tk W R m0 σ L' m where
  kept := h.kept
  at_ := h.at_
  same := h.same
  own := h.own
  live := let ⟨K, hK⟩ := h.live; ⟨K, hK.trans (hp.append_right _)⟩
  zone := fun p hq ↦ h.zone p (hq.of_perm hp.symm)
  hole := h.hole
  thr := h.thr
  new := h.new

/-- Two blocks the function holds are apart. -/
theorem blk_apart {W : BitVec 64 → Prop} {tk : List Blk} {x y : Blk} {L' : List Blk}
    (h : Body rt σ0 tk W R m0 σ (x :: y :: L') m) : Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨K, hK⟩ := h.live
  have h1 : (x :: y :: L' ++ (K ++ R)).Pairwise fun b b' : Blk ↦ Apart b.1 b.2 b'.1 b'.2 :=
    (hK.pairwise_iff fun h ↦ Or.symm h).mp h.at_.2.1.2.1
  rw [List.cons_append, List.cons_append] at h1
  exact (List.pairwise_cons.mp h1).1 y List.mem_cons_self

/-- **A callee does not write a block it was not given.** -/
theorem blk_through {G : BitVec 64 → Prop} {tk gv : List Blk} {p : BitVec 64} (he : Ent rt S σ0 ctrl t m0)
    (hB : Body rt σ0 (setBlk ctrl t) (Wr S m0) R m0 σ L m1) (hr : rspOf m1 = fr 128 m0) (hS : 128 + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hp : InBlks L p) (htk : ¬ InBlks tk p) (hG : ¬ G p) :
    m2.dmem.get? p = m1.dmem.get? p := by
  obtain ⟨h1, h2⟩ := hB.blk_byte hp
  refine e.post.2.2.2.1 p fun hw ↦ ?_
  rcases hw with hw | hw | (hw | hw) | hw
  · exact h2 hw
  · refine zone_off_stack he.pre he.ok.2.2 ?_ (hB.zone p hp)
    have h3 := he.pre.1.1
    have h4 := he.pre.1.2.1
    have h5 := fr_toNat he.pre.1 (F := 128) (by omega)
    rw [scratch_iff (by rw [hr]; omega), hr, h5] at hw
    rw [scratchRet_iff h3 h4]
    omega
  · exact hG hw
  · exact htk hw
  · exact not_isNone_of_isSome h1 hw

/-- **A callee does not write the header**, unless it is given it. -/
theorem hdr_through {G : BitVec 64 → Prop} {tk gv : List Blk} {i : Nat} (he : Ent rt S σ0 ctrl t m0)
    (hB : Body rt σ0 (setBlk ctrl t) (Wr S m0) R m0 σ L m1) (hr : rspOf m1 = fr 128 m0) (hS : 128 + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (htk : ∀ p, InBlks tk p → InBlks L p)
    (hG : ¬ G (reg m0 .rdi + BitVec.ofNat 64 i)) (hi : i < 32) :
    m2.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) = m1.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := by
  have hc := hB.callerBytes he.pre hr hS he.out.1 he.off
  refine e.post.2.2.2.1 _ fun hw ↦ ?_
  rcases hw with hw | hw | (hw | hw) | hw
  · exact (hc.2.2 i hi).1 hw
  · refine (he.out.1.2.2 i hi).2 ?_
    have h3 := he.pre.1.1
    have h4 := he.pre.1.2.1
    have h5 := fr_toNat he.pre.1 (F := 128) (by omega)
    rw [scratch_iff (by rw [hr]; omega), hr, h5] at hw
    rw [scratchRet_iff h3 h4]
    omega
  · exact hG hw
  · exact not_zone he.out.1 he.off i hi (hB.zone _ (htk _ hw))
  · exact not_isNone_of_isSome (hc.1 i hi) hw

omit [Kraken.Labels] in
/-- The size of the old block, as the code computes it. -/
theorem old_off {x : BitVec 64} {n q : Nat} (hx : x.toNat = n) (hn : n < 2 ^ 59) (hq : n + 1 = 4 * q) :
    (((x + x * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 + BitVec.ofNat 64 39) &&&
      BitVec.ofNat 64 18446744073709551600).toNat = 24 * (n + 1) := by
  rw [and_high (c := 4) (by decide)]
  have h2 : (BitVec.ofNat 64 2).toNat = 2 := rfl
  have h8 : (BitVec.ofNat 64 8).toNat = 8 := rfl
  have h39 : (BitVec.ofNat 64 39).toNat = 39 := rfl
  have e1 : (x * BitVec.ofNat 64 2).toNat = 2 * n := by
    rw [BitVec.toNat_mul, hx, h2, Nat.mod_eq_of_lt (by omega)]
    omega
  have e2 : (x + x * BitVec.ofNat 64 2).toNat = 3 * n := by
    rw [BitVec.toNat_add, hx, e1, Nat.mod_eq_of_lt (by omega)]
    omega
  have e3 : ((x + x * BitVec.ofNat 64 2) * BitVec.ofNat 64 8).toNat = 24 * n := by
    rw [BitVec.toNat_mul, e2, h8, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_add, e3, h39, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The environment of the end's walk: it writes the header. -/
abbrev env386 (m0 m : MachineData) (ret : BitVec 64) : Env :=
  wenv 128 m0 [(reg m0 .rdi, 32)] [(gotAddr "free", 8)] m ret

/-- **The header's words**, as the end's walk writes them. -/
theorem end_words {ret : BitVec 64} {S1 : SState} (h : Done rt S σ0 R ctrl t m0 σ nb b u l m)
    (hitems : t.items < 2 ^ 59) (hm : Match (env386 m0 m ret) S1 m1)
    (f0 : ∀ i < 8, findWrite 1 (0 + i) S1.mem = some (.reg .r12, i))
    (f8 : ∀ i < 8, findWrite 1 (8 + i) S1.mem = some (.reg .r8, i))
    (f16 : ∀ i < 8, findWrite 1 (16 + i) S1.mem = some (.bin .sub .W64 (.reg .r14) (.reg .rax), i)) :
    WordAt m1.dmem (reg m0 .rdi) 8 (nb + BitVec.ofNat 64 (24 * b)).toNat ∧
      WordAt m1.dmem (reg m0 .rdi + 8#64) 8 (b - 1) ∧
      WordAt m1.dmem (reg m0 .rdi + 16#64) 8 (capOf (b - 1) - t.items) := by
  have hble := h.room.le
  have hcap := h.room.cap
  have hcl := RawTable.capOf_lt (b - 1)
  have hlt : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ Nat.lt_of_lt_of_eq x.isLt (by decide)
  have e12 : (Sym.reg .r12).eval (env386 m0 m ret) = nb + BitVec.ofNat 64 (24 * b) := h.r12
  have e8 : (Sym.reg .r8).eval (env386 m0 m ret) = BitVec.ofNat 64 (b - 1) := h.r8
  have e14 : (Sym.reg .r14).eval (env386 m0 m ret) = BitVec.ofNat 64 (capOf (b - 1)) := h.r14
  have ea : (Sym.reg .rax).eval (env386 m0 m ret) = BitVec.ofNat 64 t.items := h.rax
  have w0 := word_written hm (r := 1) (o := 0) (n := 8) (b := reg m0 .rdi) (sz := 32) rfl (by decide) f0 (hlt _)
  have w8 := word_written hm (r := 1) (o := 8) (n := 8) (b := reg m0 .rdi) (sz := 32) rfl (by decide) f8 (hlt _)
  have w16 := word_written hm (r := 1) (o := 16) (n := 8) (b := reg m0 .rdi) (sz := 32) rfl (by decide) f16 (hlt _)
  rw [e12, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  rw [e8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at w8
  have c1 : (BitVec.ofNat 64 (capOf (b - 1))).toNat = capOf (b - 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have c2 : (BitVec.ofNat 64 t.items).toNat = t.items := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [sub64, e14, ea, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, c1, c2]; omega), c1, c2] at w16
  exact ⟨w0, w8, w16⟩

/-- **What the end's walk leaves**: the function's body, the new block, the header's count. -/
theorem end_keep {ret : BitVec 64} (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S)
    (h : Done rt S σ0 R ctrl t m0 σ nb b u l m) (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem (InLim (env386 m0 m ret) [(0, 0, 8), (1, 0, 24)])) :
    Body rt σ0 (setBlk ctrl t) (Wr S m0) R m0 σ (tabBlk nb b :: setBlk ctrl t) m1 ∧ TabMem m1.dmem nb b u ∧
      WordAt m1.dmem (reg m0 .rdi + 24#64) 8 t.items := by
  have hB := h.mid.base.body
  have hwin : ∀ w ∈ [((reg m0 .rdi, 32) : Blk)], Win S m0 m w := fun w hw ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact hdr_win he hB
  have hl0 := hB.at_.2.1.2.2 _ (hB.mem_live List.mem_cons_self)
  have h5 := he.pre.1.1
  have h6 := he.pre.1.2.1
  have h7 := fr_toNat he.pre.1 hS
  have ho := he.out.1.2.1
  refine ⟨hB.leaf he.wr he.pre.1 hS hwin hk hs (b := 8) rfl (by decide) (fun _ h ↦ .inl h) fun w hw p hp ↦ ?_,
    h.mid.mem.agree fun o ho' ↦ hs _ fun hi ↦ ?_, he.set.items.of_agree fun i hi ↦ ?_⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact .inl (.inr hp)
  · have hin : InBlks (tabBlk nb b :: setBlk ctrl t) (nb + BitVec.ofNat 64 o) :=
      ⟨_, List.mem_cons_self, inRange_at hl0.2.1 ho'⟩
    rcases inLim (Ws := [(reg m0 .rdi, 32)]) (b := 8) rfl hi with h1 | ⟨w, hw, h1⟩
    · refine h.mid.base.safe he (.inr (.inr hin)) ?_
      rw [h7] at h1
      rw [scratchRet_iff h5 h6]
      omega
    · rw [List.mem_singleton] at hw
      subst hw
      obtain ⟨j, hj, hq⟩ := inRange_off ((Sym.inRange_iff ho).mpr h1)
      rw [hq] at hin
      exact not_zone he.out.1 he.off j hj (hB.zone _ hin)
  · rw [show reg m0 .rdi + 24#64 + BitVec.ofNat 64 i = reg m0 .rdi + BitVec.ofNat 64 (24 + i) from addr_add _ 24 i]
    refine (hs _ fun hp ↦ ?_).trans (h.mid.base.old _ (.inl (inRange_at ho (by omega))))
    have hr := inRange_at (i := 24 + i) ho (by omega)
    obtain ⟨q, hq, x, sz, hx, h3, h4⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hx' : some (fr 128 m0, 128 + 8) = some (x, sz) := hx
      cases hx'
      refine (he.out.1.2.2 (24 + i) (by omega)).2 ?_
      simp only at h3 h4
      rw [scratchRet_iff h5 h6]
      omega
    · have hx' : some (reg m0 .rdi, 32) = some (x, sz) := hx
      cases hx'
      simp only at h4
      -- The byte's address is `24 + i` past the header's.
      unfold NoWrap at ho
      have := (reg m0 .rdi + BitVec.ofNat 64 (24 + i)).isLt
      unfold InRange at hr
      rw [BitVec.add_comm, BitVec.add_sub_cancel] at hr
      by_cases hw : (reg m0 .rdi).toNat + (24 + i) < 2 ^ 64
      · rw [toNat_add_of_lt hw] at h4
        omega
      · omega

/-- The old block's size, in the end's environment. -/
theorem end_off {ret : BitVec 64} (he : Ent rt S σ0 ctrl t m0) (h0 : t.mask ≠ 0)
    (h9 : (reg m .r9).toNat = t.mask) : ((Sym.bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.reg .r9)
      (.bin .mul .W64 (.reg .r9) (.lit 2))) (.lit 8)) (.lit 39)) (.lit 18446744073709551600)).eval
      (env386 m0 m ret)).toNat = 24 * (t.mask + 1) := by
  obtain ⟨q, hq, -⟩ := (he.pow h0).four
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  exact old_off h9 he.mask_lt hq

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {ctrl : BitVec 64} {t : SetTab} {m0 : MachineData}
  {R L : List Blk} {nb : BitVec 64} {b : Nat} {u : SetTab} {l : List Str} {st : MachineState}

/-- **From `free`'s return.** -/
theorem at401 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S) (hR : σ0.live.Perm (setBlk ctrl t ++ R))
    (hB : Body rt σ0 (setBlk ctrl t) (Wr S m0) R m0 σ [tabBlk nb b] st.data) (hf : Fr 128 8 [] pu [] m0 st.data)
    (hpost : ∀ m : MachineData, m.dmem = st.data.dmem →
      Eff rt S σ0 σ (InRange (reg m0 .rdi) 32) (setBlk ctrl t) [tabBlk nb b] m0 m → SetRehashPost rt S σ0 ctrl t m0 m)
    (hpc : st.pc = Host.addrOf (k + 401)) : Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  refine wstep (Ws := []) (Rs := []) (j := 0) hp w401 (wenv_wf he.pre.1 hS (hB.stack he.pre he.ok.2.2) (fun _ h ↦ nomatch h) .nil
    fun _ h ↦ nomatch h) hpc (by decide +kernel) rfl ⟨rfl, trivial⟩ ⟨hf.rsp, trivial⟩ trivial (fun _ h ↦ nomatch h)
    trivial trivial [] (by decide +kernel) fun lf hlf st1 hh hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨h1, h2, h3, h4⟩ := hf.back hh.1 rfl (by decide +kernel) rfl saved_all hh.2.2
  have hd : ∀ p, st1.data.dmem.get? p = st.data.dmem.get? p := fun p ↦ hs p fun ⟨_, h, _⟩ ↦ nomatch h
  have hdm : st1.data.dmem = st.data.dmem := Std.ExtHashMap.ext_getElem? hd
  have hB1 := hB.congr hdm
  exact .done _ (.inl ⟨h1, h2, hpost _ hdm (hB1.eff hR (.refl _) (fun _ h ↦ h) h3 h4)⟩)

/-- **The old block goes back to `free`.** -/
theorem free_end (hp : NativeRustcX64.Placed code k) (hfree : FreeSpec rt S0) (he : Ent rt S σ0 ctrl t m0) (hS : 128 + S0 ≤ S)
    (hR : σ0.live.Perm (setBlk ctrl t ++ R)) (h0 : t.mask ≠ 0) (hroom : Room t nb b) (hfill : Filled (b - 1) u l)
    (hall : l.Perm (setStrs t))
    (hB1 : Body rt σ0 (setBlk ctrl t) (Wr S m0) R m0 σ (tabBlk nb b :: setBlk ctrl t) st.data)
    (hf1 : Fr 128 0 [] pu [] m0 st.data) (hm1 : TabMem st.data.dmem nb b u) (hdi : reg st.data .rdi = oldAt ctrl t)
    (hpc1 : st.pc = Kraken.label! "free" ∧ retOf st.data = Host.addrOf (k + 401))
    (w0 : WordAt st.data.dmem (reg m0 .rdi) 8 (nb + BitVec.ofNat 64 (24 * b)).toNat)
    (w8 : WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 (b - 1))
    (w16 : WordAt st.data.dmem (reg m0 .rdi + 16#64) 8 (capOf (b - 1) - t.items))
    (w24 : WordAt st.data.dmem (reg m0 .rdi + 24#64) 8 t.items) :
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  have hS' : 128 ≤ S := by omega
  have hblk := he.blk h0
  have hB1' := hB1
  rw [hblk] at hB1'
  have hl0 := hB1.at_.2.1.2.2 _ (hB1.mem_live List.mem_cons_self)
  have hmem : tabBlk (oldAt ctrl t) (t.mask + 1) ∈ tabBlk nb b :: setBlk ctrl t := by
    rw [hblk]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hlive := hB1.at_.2.1.2.2 _ (hB1.mem_live hmem)
  have hne : reg st.data .rdi ≠ 0 := by
    rw [hdi]
    exact hlive.2.2.1
  have hbk := hB1.blk he.pre he.ok.2.2 hf1.rsp0 hS hmem
  refine Eventually.bind (Spec.apply (hfree σ (25 * (t.mask + 1) + 16)) hpc1.1
    ⟨⟨hB1.rtPre he.pre he.ok.2.2 hf1.rsp0 hS, .inr ⟨by rw [hdi]; exact hB1.mem_live hmem, by rw [hdi]; exact hlive.1,
      by rw [hdi]; exact hlive.2.1, by rw [hdi]; exact fun i hi ↦ (hbk.2.2 i hi).2⟩⟩, hf1.df⟩) fun st2 ⟨h1, h2, hfp, h4⟩ ↦ ?_
  obtain ⟨σ', e⟩ := Eff.of_free hfp hne h4
  rw [hdi] at e
  have hperm : (tabBlk nb b :: setBlk ctrl t).Perm ([tabBlk (oldAt ctrl t) (t.mask + 1)] ++ [tabBlk nb b]) := by
    rw [hblk]
    exact .swap _ _ _
  obtain ⟨hB2, hf2⟩ := eff_next (b := 8) hB1 hf1 he.pre he.ok.2.2 hS (fun _ h ↦ .inl h) (Nat.le_refl _) rfl rfl e h2
    hperm (fun _ h ↦ h.elim) fun _ _ _ h ↦ h
  have htk : ∀ p, InBlks [tabBlk (oldAt ctrl t) (t.mask + 1)] p → InBlks (tabBlk nb b :: setBlk ctrl t) p :=
    fun p ⟨x, hx, hp⟩ ↦ ⟨x, by rw [List.mem_singleton] at hx; rw [hx]; exact hmem, hp⟩
  have hap := blk_apart hB1'
  have hm2 : TabMem st2.data.dmem nb b u := hm1.agree fun o ho ↦
    blk_through he hB1 hf1.rsp0 hS e ⟨_, List.mem_cons_self, inRange_at hl0.2.1 ho⟩
      (fun h ↦ not_inRange_of_apart hl0.2.1 hlive.2.1 hap (inRange_at hl0.2.1 ho) (inBlks_single.mp h)) id
  have hw2 : ∀ o v, o + 8 ≤ 32 → WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v →
      WordAt st2.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v := fun o v ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [addr_add]
    exact hdr_through he hB1 hf1.rsp0 hS e htk id (by omega)
  have z0 : reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi := BitVec.add_zero _
  have w0' := hw2 0 _ (by omega) (by rw [z0]; exact w0)
  rw [z0] at w0'
  refine at401 hp he hS' hR hB2 hf2 (fun m hd e' ↦ ?_) (h1.trans hpc1.2)
  exact post_of hroom he.tab e' hl0.2.1 (hd ▸ hm2) hfill hall (hd ▸ w0') (hd ▸ hw2 8 _ (by omega) w8)
    (hd ▸ hw2 16 _ (by omega) w16) (hd ▸ hw2 24 _ (by omega) w24)

/-- **The return without a call**: there is no old block. -/
theorem end_ret (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S) (hR : σ0.live.Perm (setBlk ctrl t ++ R))
    (h : Done rt S σ0 R ctrl t m0 σ nb b u l st.data) (h0 : t.mask = 0) {S1 : SState} {ret : BitVec 64}
    {st1 : MachineState} (hm : Match (env386 m0 st.data ret) S1 st1.data)
    (hk : Kept st.data.dmem st1.data.dmem)
    (hs : SameOutside st.data.dmem st1.data.dmem (InLim (env386 m0 st.data ret) [(0, 0, 8), (1, 0, 24)]))
    (hsp : S1.reg .rsp = some (.ptr 0 ((128 + 8 : Nat) : Int))) (hpo : poppedOk pu S1 = true)
    (hpc : (Stop.ret (.load 0 128 8)).Ok (env386 m0 st.data ret) k st1) (hitems : t.items < 2 ^ 59)
    (f0 : ∀ i < 8, findWrite 1 (0 + i) S1.mem = some (.reg .r12, i))
    (f8 : ∀ i < 8, findWrite 1 (8 + i) S1.mem = some (.reg .r8, i))
    (f16 : ∀ i < 8, findWrite 1 (16 + i) S1.mem = some (.bin .sub .W64 (.reg .r14) (.reg .rax), i)) :
    Goal rt S σ0 ctrl t m0 st1 := by
  obtain ⟨hB1, hm1, w24⟩ := end_keep he hS h hk hs
  have hl0 := hB1.at_.2.1.2.2 _ (hB1.mem_live List.mem_cons_self)
  obtain ⟨w0, w8, w16⟩ := end_words h hitems hm f0 f8 f16
  obtain ⟨h1, h2, h3, h4⟩ := h.mid.base.fr.back hm hsp hpo rfl saved_all hpc
  exact .inl ⟨h1, h2, post_of h.room he.tab (hB1.eff hR (.of_eq (by rw [Ent.blk0 h0])) (fun _ h ↦ h) h3 h4) hl0.2.1 hm1
    h.mid.fill h.all w0 w8 w16 w24⟩

omit [Host] in
/-- No table is so large that its block's size wraps around to `0`. The code's constant is a variable here: the
elaborator would unfold the literal. -/
theorem no_wrap {n N : Nat} (hn : n < 2 ^ 59) (hN : ¬ N < 25 * 2 ^ 59) : (24 * (n + 1) + n) % 2 ^ 64 ≠ N :=
    fun h ↦ by
  have h1 : 24 * (n + 1) + n < 25 * 2 ^ 59 := by omega
  have h2 : (24 * (n + 1) + n) % 2 ^ 64 = 24 * (n + 1) + n := Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))
  exact hN (Nat.lt_of_le_of_lt (Nat.le_of_eq (h.symm.trans h2)) h1)

/-- **The old block's size is never `0`**, as the code checks it. -/
theorem end_size (he : Ent rt S σ0 ctrl t m0) (h0 : t.mask ≠ 0) {m : MachineData} {ret : BitVec 64}
    (h9 : (reg m .r9).toNat = t.mask) (hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.bin .and .W64 (.bin .add .W64
      (.bin .mul .W64 (.bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .r9) (.lit 2))) (.lit 8)) (.lit 39))
        (.lit 18446744073709551600)) (.reg .r9)) (.lit 18446744073709551599)).eval (env386 m0 m ret) = true) :
    False := by
  have h1 := congrArg BitVec.toNat (add64.symm.trans (of_decide_eq_true (eq64.symm.trans hc)))
  have er : ((Sym.reg .r9).eval (env386 m0 m ret)).toNat = t.mask := h9
  rw [BitVec.toNat_add, end_off he h0 h9, er] at h1
  exact no_wrap he.mask_lt (show ¬ (BitVec.ofNat 64 18446744073709551599).toNat < 25 * 2 ^ 59 by decide) h1

/-- **The end.** -/
theorem at386 (hp : NativeRustcX64.Placed code k) (hfree : FreeSpec rt S0) (he : Ent rt S σ0 ctrl t m0) (hS : 128 + S0 ≤ S)
    (hR : σ0.live.Perm (setBlk ctrl t ++ R)) (h : Done rt S σ0 R ctrl t m0 σ nb b u l st.data)
    (hpc : st.pc = Host.addrOf (k + 386)) : Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  have hS' : 128 ≤ S := by omega
  have hB := h.mid.base.body
  have hf := h.mid.base.fr
  have hfr : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hwin : ∀ w ∈ [((reg m0 .rdi, 32) : Blk)], Win S m0 st.data w := fun w hw ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact hdr_win he hB
  have hmask := he.mask_lt
  have hitems : t.items < 2 ^ 59 := by
    have := he.items_eq
    have := RawTable.capOf_lt t.mask
    omega
  have h9 : (reg st.data .r9).toNat = t.mask := by rw [h.r9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wstep (Ws := [(reg m0 .rdi, 32)]) (Rs := [(gotAddr "free", 8)]) (j := 401) hp w386
    (wenv_wf he.pre.1 hS' (hB.stack he.pre he.ok.2.2) (fun r hr ↦ ?_) (List.pairwise_singleton _ _) fun w hw r hr ↦ ?_) hpc
    (by decide +kernel) rfl ⟨rfl, rfl, rfl, trivial⟩ ⟨hf.rsp, h.r15.trans (BitVec.add_zero _).symm, trivial⟩
    ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8), (1, 0, 24)] (by decide +kernel)
    fun lf hlf st1 hh hk hs ↦ ?_
  · rcases List.mem_append.mp hr with hr | hr
    · exact hwin r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact slot_win he.pre hB.at_ hfr
  · rw [List.mem_singleton] at hw hr
    subst hw hr
    exact slot_apart he.pre he.out (Nat.succ_pos _) hfr
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hB.at_ hfr
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := hh
    exact .done _ (end_ret he hS' hR h (h9.symm.trans (congrArg BitVec.toNat (zero64 hc.1))) hm hk hs rfl
      (by decide +kernel) hpc1 hitems (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := hh
    exact (end_size he (fun h0 ↦ ne64 hc.2.1 (BitVec.eq_of_toNat_eq (h9.trans h0))) h9 hc.1).elim
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, hc, hpc1⟩ := hh
  have h0 : t.mask ≠ 0 := fun h0 ↦ ne64 hc.2.1 (BitVec.eq_of_toNat_eq (h9.trans h0))
  obtain ⟨hB1, hm1, w24⟩ := end_keep he hS' h hk hs
  obtain ⟨w0, w8, w16⟩ := end_words h hitems hm (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hf1 : Fr 128 0 [] pu [] m0 st1.data := hf.next he.pre.1 hS' hwin hm hs (b := 8) rfl (by decide) rfl rfl
  have hdi : reg st1.data .rdi = oldAt ctrl t := by
    have e : (Sym.reg .rdi).eval (env386 m0 st.data (Host.addrOf (k + 401)).toBitVec) = ctrl := h.rdi
    refine (hm.regs .rdi _ rfl).trans (sub64.trans ?_)
    rw [e]
    refine congrArg (ctrl - ·) (BitVec.eq_of_toNat_eq ?_)
    rw [end_off he h0 h9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact free_end hp hfree he hS hR h0 h.room h.mid.fill h.all hB1 hf1 hm1 hdi hpc1 w0 w8 w16 w24

end

end

end ProverAsm.Runtime.Topo.HashSet.Rehash
