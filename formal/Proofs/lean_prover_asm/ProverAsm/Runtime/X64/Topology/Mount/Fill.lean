module

public import ProverAsm.Runtime.X64.Topology.Mount.Rear
public import ProverAsm.Runtime.Mono
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import all ProverAsm.Runtime.X64.Topology.Mount.ScanWalks

/-!
# `find_mountpoint`: a chunk is added to the line

`Ln` is the state at the head of the loop that reads a line, `143`: the line so far `T` and the chunk's rest `w.C`. With a chunk (`at182`) the code looks for a line feed, appends what comes before it, itself
included, to the line (`at265`: `do_reserve_and_handle` if there is no room, then `memcpy`), and goes back for more or
on to the search (`at278`; `Done`).
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le bytesOf
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- The registers of the reading loop: the line's length twice, the chunk's end. -/
abbrev rgL (w : W) (n : Nat) : List (Reg64 × BitVec 64) :=
  [(.r12, BitVec.ofNat 64 n), (.r14, BitVec.ofNat 64 n), (.rbx, BitVec.ofNat 64 (w.P + w.C.length))]

/-- `n` bytes of the chunk are used. -/
abbrev W.eat (w : W) (n : Nat) : W := { w with P := w.P + n, C := w.C.drop n }

/-- **The state at `143`**, the line so far `T`. -/
structure Ln [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (m0 :
    MachineData)
    (σ : RtState) (w : W) (T : List UInt8) (m : MachineData) : Prop where
  ok : w.Ok
  an : An rt S σ0 R m0 8 σ w [(520, BitVec.ofNat 64 T.length)] (rgL w T.length) 0 T m
  rcx : reg m .rcx = BitVec.ofNat 64 w.P
  len : T.length ≤ w.cap

/-- **The state at `310` with a line** `T`, its line feed included; empty at the end of the file. -/
structure Done [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk)
    (m0 : MachineData) (σ : RtState) (w : W) (T : List UInt8) (m : MachineData) : Prop where
  ok : w.Ok
  an : An rt S σ0 R m0 8 σ w [(520, BitVec.ofNat 64 T.length)] ((.r13, 0#64) :: rgL w T.length) 0 T m
  rcx : reg m .rcx = BitVec.ofNat 64 w.P
  len : T.length ≤ w.cap

/-- **What a chunk leads to**: `N` bytes are in the line and the chunk. The way back to `143`, with less left of the chunk than `n`; and `310`. -/
structure Next [Host] (Q : MachineState → Prop) (rt : Runtime) (S k : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData) (N n : Nat) : Prop where
  more : ∀ st' σ' w' T', st'.pc = Host.addrOf (k + 143) → Ln rt S σ0 R m0 σ' w' T' st'.data → w'.C.length < n → T'.length + w'.C.length = N →
    Eventually (step1 Host.exe) Q st'
  done : ∀ st' σ' w' T', st'.pc = Host.addrOf (k + 310) → Done rt S σ0 R m0 σ' w' T' st'.data → T'.length + w'.C.length = N → Eventually (step1 Host.exe) Q st'

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {R L L' : List Blk}
  {m0 m m1 : MachineData} {ex : List (Nat × BitVec 64)} {d : Nat}

/-- The blocks in another order. -/
theorem Fm.perm (h : Fm rt S σ0 R m0 d σ L ex m) (hL : L.Perm L') : Fm rt S σ0 R m0 d σ L' ex m :=
  ⟨⟨h.body.kept, h.body.at_, h.body.same, h.body.own, h.body.live.imp fun _ hK ↦ hK.trans (hL.append_right _),
    fun p ⟨b, hb, hp⟩ ↦ h.body.zone p ⟨b, hL.mem_iff.mpr hb, hp⟩, h.body.hole, h.body.thr, h.body.new⟩, h.fr, h.rbp⟩

/-- Two of the function's blocks are apart. -/
theorem Fm.apart {b c : Blk} (h : Fm rt S σ0 R m0 d σ (b :: c :: L) ex m) : Apart b.1 b.2 c.1 c.2 := by
  obtain ⟨K, hK⟩ := h.body.live
  have hd := h.body.at_.2.1.2.1
  unfold LiveDisjoint at hd
  replace hd := (hK.pairwise_iff (R := fun x y : Blk ↦ Apart x.1 x.2 y.1 y.2) fun h ↦ Or.symm h).mp hd
  exact (List.pairwise_cons.mp hd).1 c List.mem_cons_self

/-- **A call that writes its caller's blocks `L`**, and nothing of the runtime's. -/
theorem eff_blk (h : CallOk rt S' σ L m) (hsv : Saved m m1)
    (hs : SameOutside m.dmem m1.dmem fun p ↦ scratch m S' p ∨ InBlks L p) (hd : m1.df = false) :
    Eff rt S' σ σ NoG L L m m1 := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨R', hR⟩, h4⟩ := h
  have hW : WrOk σ L m (scratch m S') := ⟨fun p hp ↦ ⟨stackOk_mapped h1.1 (scr_ret h1.1 hp),
    zone_off_stack h1 h4 (scr_ret h1.1 hp)⟩, fun l hl i hi hp ↦ h1.2.2.2.2.2 l hl i hi (scr_ret h1.1 hp)⟩
  exact ((Body.start h1 hR).write hW hsv.2 hs fun _ h ↦ h).eff hR (.refl _) (fun _ h ↦ .inl h) hsv.1 hd

variable {w : W} {rg : List (Reg64 × BitVec 64)} {i : Nat} {T : List UInt8}

/-- A part of the chunk is used. -/
theorem An.eat (h : An rt S σ0 R m0 d σ w ex rg i T m) {n : Nat} (hn : n ≤ w.C.length) :
    An rt S σ0 R m0 d σ (w.eat n) ex rg i T m :=
  ⟨h.fm, fun j hj ↦ by
    have hj' : n + j < w.C.length := by rw [show (w.eat n).C = w.C.drop n from rfl, List.length_drop] at hj; omega
    have := h.chunk (n + j) hj'
    rw [addr_add] at this
    show m.dmem.get? (w.B + BitVec.ofNat 64 (w.P + n) + BitVec.ofNat 64 j) = some (w.C.drop n)[j]
    rw [addr_add, Nat.add_assoc, this, List.getElem_drop], h.text, h.regs⟩

omit [Kraken.Labels] in
theorem W.Ok.eat (h : w.Ok) {n : Nat} (hn : n ≤ w.C.length) : (w.eat n).Ok :=
  ⟨h.cap, by
    have := h.chunk
    show w.P + n + (w.C.drop n).length ≤ 8192
    rw [List.length_drop]
    omega⟩

/-- `cmovb`, of two values in order. -/
theorem min_eval {env : Env} {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (h : y ≤ x) (hx : x < 2 ^ 64) :
    (Sym.ite (.cmp .ult .W64 a b) a b).eval env = BitVec.ofNat 64 y := by
  rw [HashSet.ite_false (by
    rw [ult64, ha, hb, nlit hx, nlit (by omega)]
    exact decide_eq_false (by omega))]
  exact hb

end

section
variable [Host] {rt : Runtime} {Q : MachineState → Prop} {S S0 k j : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R : List Blk} {m0 : MachineData} {w : W} {T : List UInt8}
  {ex : List (Nat × BitVec 64)} {rg : List (Reg64 × BitVec 64)} {st : MachineState}

/-- **From `278`**: `n` bytes are appended. -/
theorem at278 (c : Cx rt Q S S0 k σ0 tb e R m0) (hw : w.Ok) {n : Nat} (hn : n ≤ w.C.length)
    (hT : T.length + n ≤ w.cap)
    (h : An rt S σ0 R m0 8 σ w [] ((.r15, BitVec.ofNat 64 n) :: rgL w T.length) 0 (T ++ w.C.take n) st.data)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 w.P) (hpc : st.pc = Host.addrOf (k + 278))
    (nx : Next Q rt S k σ0 R m0 (T.length + w.C.length) w.C.length) :
    Eventually (step1 Host.exe) Q st := by
  have hcap := h.cap_lt
  have hch := hw.chunk
  have hl : (T ++ w.C.take n).length = T.length + n := by
    rw [List.length_append, List.length_take, Nat.min_eq_left hn]
  have hT' : 0 + (T ++ w.C.take n).length ≤ w.cap := by omega
  have e12 : reg st.data .r12 = BitVec.ofNat 64 T.length := h.rv (r := .r12) (by simp)
  have e14 : reg st.data .r14 = BitVec.ofNat 64 T.length := h.rv (r := .r14) (by simp)
  have e15 : reg st.data .r15 = BitVec.ofNat 64 n := h.rv (r := .r15) (by simp)
  have ebx : reg st.data .rbx = BitVec.ofNat 64 (w.P + w.C.length) := h.rv (r := .rbx) (by simp)
  have v12 : ∀ ret, (Sym.bin .add .W64 (.reg .r15) (.reg .r12)).eval (fenv m0 [] [] st.data ret) =
      BitVec.ofNat 64 (T ++ w.C.take n).length := fun ret ↦ Eq.trans (addv e15 e12) (by rw [hl, Nat.add_comm])
  have v14 : ∀ ret, (Sym.bin .add .W64 (.reg .r15) (.reg .r14)).eval (fenv m0 [] [] st.data ret) =
      BitVec.ofNat 64 (T ++ w.C.take n).length := fun ret ↦ Eq.trans (addv e15 e14) (by rw [hl, Nat.add_comm])
  have vcx : ∀ ret, (Sym.ite (.cmp .ult .W64 (.reg .rbx) (.bin .add .W64 (.reg .r15) (.reg .rcx))) (.reg .rbx)
      (.bin .add .W64 (.reg .r15) (.reg .rcx))).eval (fenv m0 [] [] st.data ret) = BitVec.ofNat 64 (w.P + n) :=
    fun ret ↦ min_eval ebx (Eq.trans (addv e15 hcx) (congrArg _ (Nat.add_comm _ _))) (by omega) (by omega)
  have vbx : BitVec.ofNat 64 (w.P + w.C.length) = BitVec.ofNat 64 ((w.eat n).P + (w.eat n).C.length) := by
    show _ = BitVec.ofNat 64 (w.P + n + (w.C.drop n).length)
    rw [List.length_drop, show w.P + n + (w.C.length - n) = w.P + w.C.length by omega]
  have hrest : (w.eat n).C.length = w.C.length - n := List.length_drop
  have hD : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 310) →
      An rt S σ0 R m0 8 σ (w.eat n) [(520, BitVec.ofNat 64 (T ++ w.C.take n).length)]
        ((.r13, 0#64) :: rgL (w.eat n) (T ++ w.C.take n).length) 0 (T ++ w.C.take n) st'.data →
      reg st'.data .rcx = BitVec.ofNat 64 (w.P + n) → Eventually (step1 Host.exe) Q st' :=
    fun st' p' h' hc' ↦ nx.done st' σ (w.eat n) _ p' ⟨hw.eat hn, h', hc', by rw [hl]; exact hT⟩ (by omega)
  refine Fm.step0 (j := 0) c.hp w278 c.he c.hS' h.fm hpc rfl [(0, 448, 456), (0, 520, 528)] (by decide +kernel) rfl
    (fun _ h ↦ h) rfl ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩ <;> (
      have h1 := (((((h.leaf hw hT' l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).add
        (l.word 520 _ (by decide) rfl (v12 _))).addReg (r := .rbx)
          ((l.hm.regs .rbx _ rfl).trans (ebx.trans vbx))).addReg (r := .r14) ((l.hm.regs .r14 _ rfl).trans (v14
              _))).addReg
        (r := .r12) ((l.hm.regs .r12 _ rfl).trans (v12 _))).eat hn
      have hc1 := (l.hm.regs .rcx _ rfl).trans (vcx _))
  · exact hD st1 l.pc (h1.addReg (r := .r13) (l.hm.regs .r13 _ rfl)) hc1
  · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h2 ↦ ne64 (of_not_t l.hc.1) (by rw [h2] at e15; exact e15)
    exact nx.more st1 σ (w.eat n) _ l.pc ⟨hw.eat hn, h1, hc1, by rw [hl]; exact hT⟩ (by omega) (by omega)
  · exact hD st1 l.pc (h1.addReg (r := .r13) (l.hm.regs .r13 _ rfl)) hc1

/-- **`memcpy`** of `n` bytes of the chunk to the end of the line. -/
theorem An.cpy (h : An rt S σ0 R m0 0 σ w ex rg 0 T st.data) (c : Cx rt Q S S0 k σ0 tb e R m0) (hw : w.Ok)
    (hpc : st.pc = Kraken.label! "memcpy" ∧ retOf st.data = Host.addrOf (k + j)) {n : Nat} (hn0 : 0 < n)
    (hn : n ≤ w.C.length) (hT : T.length + n ≤ w.cap) (hdi : reg st.data .rdi = w.p + BitVec.ofNat 64 T.length)
    (hsi : reg st.data .rsi = w.B + BitVec.ofNat 64 w.P) (hdx : reg st.data .rdx = BitVec.ofNat 64 n)
    (hks : keptOk (ex ++ core m0 w) = true) (hg : (rg.all fun q ↦ calleeSaved q.1) = true)
    (cont : ∀ st', st'.pc = Host.addrOf (k + j) → An rt S σ0 R m0 8 σ w ex rg 0 (T ++ w.C.take n) st'.data →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hch := hw.chunk
  have hcap := h.cap_lt
  have hP := h.fm.blk_lt An.memP
  have hB := h.fm.blk_lt An.memB
  have hdx' : (reg st.data .rdx).toNat = n := by rw [hdx, nlit (by omega)]
  have hsw : w.L.Perm ([(w.p, w.cap)] ++ [(w.B, 8192)]) := List.Perm.swap _ _ _
  have hok := h.fm.callOk c.he c.hS hsw
  have hst : StackOk st.data S0 := hok.1.1.1
  have hd := h.fm.blkCb c.he c.hS An.memP hT
  have hs := h.fm.blkCb c.he c.hS An.memB (o := w.P) (k := n) (by omega)
  have hap : Apart (w.p + BitVec.ofNat 64 T.length) n (w.B + BitVec.ofNat 64 w.P) n := by
    have h1 := h.fm.apart
    unfold Apart at h1 ⊢
    rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
    simp only at h1
    omega
  have hap' : Apart (w.p + BitVec.ofNat 64 T.length) n (rspOf st.data) 8 := by
    have h1 := (h.fm.frame_apart c.he c.hS' (o := 0) (n := 8) (by decide) (by decide) An.memP hn0 hT).symm
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
    rw [h.fm.fr.rsp0]
    exact h1
  have hscr : ∀ p, InRange w.p w.cap p → ¬ scratch st.data S0 p := fun p hp hq ↦
    hok.2.2 p ⟨_, List.mem_singleton_self _, hp⟩ (scr_ret hst hq)
  have hin : ∀ y < n, InRange w.p w.cap (w.p + BitVec.ofNat 64 T.length + BitVec.ofNat 64 y) := fun y hy ↦ by
    rw [addr_add]
    exact Hrk.inRange_at (h.fm.blkRd An.memP).2 (show T.length + y < w.cap by omega)
  refine Eventually.bind (Spec.apply c.hD.memcpy hpc.1 ⟨⟨StackOk.down hst (Nat.zero_le _),
      by rw [hdi, hdx']; exact hd.1,
    by rw [hsi, hdx']; exact hs.1, by rw [hdi, hdx']; exact hd.2.1, by rw [hsi, hdx']; exact hs.2.1,
    by rw [hdi, hsi, hdx']; exact hap, by rw [hdi, hdx']; exact hap'⟩, hst, .of_rt (.of hok.1.2.2 h.fm.fr.df) hok.1.1 fun q hq ↦ by
      rw [hdi, hdx'] at hq
      obtain ⟨y, hy, rfl⟩ := inRange_off hq
      obtain ⟨i, hi, e⟩ := inRange_off (hin y hy)
      rw [e]
      exact hok.1.1.2.2.1.1 _ (h.fm.body.mem_live An.memP) i hi⟩) fun st2 ⟨p1, p2, h3, h4⟩ ↦ ?_
  obtain ⟨hsv, hsm⟩ := memcpy_same h3
  obtain ⟨⟨d', hq, hd'⟩, -⟩ := h3
  have hby := hq.2.1
  rw [hdi, hdx'] at hsm
  have hbo : NativeRustcX64.bytesOf st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat = w.C.take n := by
    have h5 := bytesOf_part h.chunk (a := 0) (n := n) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, part, List.drop_zero, Nat.zero_add, Nat.sub_zero] at h5
    rw [hsi, hdx', h5]
  rw [hdi, hbo] at hby
  have hdl : ∀ q, InRange (w.p + BitVec.ofNat 64 T.length) n q → InRange w.p w.cap q := fun q hq ↦ by
    obtain ⟨y, hy, rfl⟩ := inRange_off hq
    exact hin y hy
  have ef := eff_blk hok hsv (fun q hq' ↦ hsm q fun h' ↦ hq' (h'.imp id fun h' ↦
    ⟨_, List.mem_singleton_self _, hdl q h'⟩)) h4
  have b := h.fm.ret0 c.he c.hS hpc.2 p1 p2 ef hsw hks
  refine cont st2 b.pc ⟨b.fm.perm (List.Perm.swap _ _ _),
    bytes_keep (h.fm.blkRd An.memB).2 (by omega) h.chunk fun q hq' ↦ b.blk _ (List.mem_singleton_self _) q hq' id,
    fun y hy ↦ ?_, fun q hq' ↦ (b.sv q.1 (List.all_eq_true.mp hg q hq')).trans (h.regs q hq')⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    by_cases hyT : y < T.length
    · rw [List.getElem_append_left hyT]
      have h6 := h.text y hyT
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h6
      rw [← h6]
      have h7 := Hrk.inRange_at (h.fm.blkRd An.memP).2 (show y < w.cap by omega)
      refine hsm _ fun h' ↦ h'.elim (hscr _ h7) fun h' ↦ ?_
      have h8 := (Sym.inRange_iff hd.2.1).mp h'
      rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)] at h8
      omega
    · have hy' : y - T.length < (w.C.take n).length := by
        rw [List.length_append] at hy
        omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hyT)]
      have h6 := hby (y - T.length) hy'
      have hyn : y - T.length < n := by rw [List.length_take] at hy'; omega
      have h7 := (hd' _ (hscr _ (hin _ hyn))).trans h6
      rw [addr_add, show T.length + (y - T.length) = y by omega] at h7
      exact h7

/-- **From `270`**: there is room for `n` bytes more. -/
theorem at270 (c : Cx rt Q S S0 k σ0 tb e R m0) (hw : w.Ok) {n : Nat} {v : BitVec 64} (hn : n ≤ w.C.length)
    (hn0 : 0 < n) (hT : T.length + n ≤ w.cap)
    (h : An rt S σ0 R m0 8 σ w [(600, v), (576, BitVec.ofNat 64 w.P)] ((.r13, w.B + BitVec.ofNat 64 w.P) ::
      (.r15, BitVec.ofNat 64 n) :: rgL w T.length) 0 T st.data) (hpc : st.pc = Host.addrOf (k + 270))
    (nx : Next Q rt S k σ0 R m0 (T.length + w.C.length) w.C.length) :
    Eventually (step1 Host.exe) Q st := by
  have hT0 : 0 + T.length ≤ w.cap := by omega
  refine Fm.stepS (j := 276) c.hp w270 c.he c.hS' h.fm (h.fm.rt_slot c.he (by simp [runtimeSyms])) hpc rfl [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 l ↦ ?_, trivial⟩
  refine (h.leaf hw hT0 l (d := 0) rfl rfl rfl fun _ h ↦ h).cpy c hw l.pc hn0 hn hT
    ((l.hm.regs .rdi _ rfl).trans (ptrv (h.load (by simp)) (h.rv (r := .r12) (by simp))))
    ((l.hm.regs .rsi _ rfl).trans (h.rv (r := .r13) (by simp)))
    ((l.hm.regs .rdx _ rfl).trans (h.rv (r := .r15) (by simp))) rfl rfl fun st2 p2 h2 ↦ ?_
  have hT2 : 0 + (T ++ w.C.take n).length ≤ w.cap := by
    rw [List.length_append, List.length_take, Nat.min_eq_left hn]
    omega
  refine Fm.step0 (ex' := core m0 w) (j := 0) c.hp w276 c.he c.hS' h2.fm p2 rfl [] (by decide +kernel) rfl
    (fun _ h ↦ List.mem_append_right _ h) rfl ⟨fun st3 l3 ↦ ?_, trivial⟩
  exact at278 c hw hn hT (h2.leaf (ex' := []) hw hT2 l3 (d := 8) rfl rfl rfl fun q hq ↦
    List.mem_cons_of_mem _ hq) ((l3.hm.regs .rcx _ rfl).trans (h2.load (by simp))) l3.pc nx

end

end

end ProverAsm.Runtime.Topo.Mount
