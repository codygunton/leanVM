module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Mount.State

/-!
# `find_mountpoint`: what is kept while a line is read and searched

`W` names what a line's search leaves alone: the line's buffer (`p`, `cap`), the read buffer `B`, its bytes `C` from `P`
on that are not consumed, the descriptor, and what is left of the file, `bs`. `An … d σ w ex rg i T m` is the state:
RSP `d` above the frame's base, the frame's fixed words (`core`) and the words `ex`, the callee-saved registers `rg`,
and the text `T` at offset `i` of the line's buffer. `An.leaf` is a walk, `An.kp` a search, `An.call` a call that leaves
the runtime alone, `An.callF` one that writes a part of the frame.
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- **What a line's search leaves alone.** -/
structure W where
  p : BitVec 64
  cap : Nat
  B : BitVec 64
  f : BitVec 64
  fd : BitVec 32
  bs : List UInt8
  P : Nat
  C : List UInt8

/-- The function's blocks. -/
abbrev W.L (w : W) : List Blk := [(w.B, 8192), (w.p, w.cap)]

/-- **Its facts.** -/
structure W.Ok (w : W) : Prop where
  cap : 0 < w.cap
  fd : w.f.toNat / 2 ^ 32 = w.fd.toNat
  chunk : w.P + w.C.length ≤ 8192

/-- The frame's fixed words: the path, the line's `Vec` (its capacity and address), the read buffer, the address again,
the descriptor in the high half of a word, the result's address. -/
abbrev core (m0 : MachineData) (w : W) : List (Nat × BitVec 64) :=
  [(480, reg m0 .rdx), (488, reg m0 .rsi), (504, BitVec.ofNat 64 w.cap), (512, w.p), (528, w.B), (552, w.p), (584, w.f),
    (592, reg m0 .rdi)]

/-- **The state while a line is searched.** -/
structure An [Kraken.Labels] {rt : Runtime} (M : MountInfo rt) (S : Nat) (σ0 : RtState) (R : List Blk)
    (m0 : MachineData) (d : Nat) (σ : RtState) (w : W) (ex : List (Nat × BitVec 64)) (rg : List (Reg64 × BitVec 64))
    (i : Nat) (T : List UInt8) (m : MachineData) : Prop where
  fm : Fm rt S σ0 R m0 d σ w.L (ex ++ core m0 w) m
  rest : M.Rest σ m.dmem w.fd w.bs
  chunk : BytesAt m.dmem (w.B + BitVec.ofNat 64 w.P) w.C
  text : BytesAt m.dmem (w.p + BitVec.ofNat 64 i) T
  regs : ∀ q ∈ rg, reg m q.1 = q.2

/-- A leaf leaves the registers `rg` alone. -/
def keepG (rg : List (Reg64 × BitVec 64)) (S1 : SState) : Bool := rg.all fun q ↦ decide (S1.reg q.1 = some (.reg q.1))

/-- The callee's bytes `n` from `a` of the frame. -/
abbrev fbs (m0 : MachineData) (a n : Nat) : BitVec 64 → Prop := InRange (fb m0 + BitVec.ofNat 64 a) n

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {M : MountInfo rt} {S S' : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R : List Blk}
  {m0 m m1 : MachineData} {w : W} {ex ex' : List (Nat × BitVec 64)} {rg rg' : List (Reg64 × BitVec 64)} {i d : Nat}
  {T : List UInt8}

omit [Kraken.Labels] in
theorem An.memB : (w.B, 8192) ∈ w.L := List.mem_cons_self

omit [Kraken.Labels] in
theorem An.memP : (w.p, w.cap) ∈ w.L := List.mem_cons_of_mem _ List.mem_cons_self

/-- The buffer is smaller than half the address space. -/
theorem An.cap_lt (h : An M S σ0 R m0 d σ w ex rg i T m) : w.cap < 2 ^ 63 := (h.fm.blk_lt An.memP).1

/-- **The text**, as the searches need it. -/
theorem An.txt (h : An M S σ0 R m0 d σ w ex rg i T m) (hT : i + T.length ≤ w.cap) :
    TextAt m.dmem (w.p + BitVec.ofNat 64 i) T :=
  ⟨h.text, by
    have h1 := h.fm.blk_lt An.memP
    unfold NoWrap
    rw [toNat_add_of_lt (by omega)]
    omega⟩

/-- Fewer facts. -/
theorem An.sub (h : An M S σ0 R m0 d σ w ex rg i T m) (h1 : ∀ q ∈ ex', q ∈ ex ++ core m0 w) (h2 : ∀ q ∈ rg', q ∈ rg) :
    An M S σ0 R m0 d σ w ex' rg' i T m :=
  ⟨h.fm.sub fun q hq ↦ (List.mem_append.mp hq).elim (h1 q) (List.mem_append_right _), h.rest, h.chunk, h.text,
    fun q hq ↦ h.regs q (h2 q hq)⟩

/-- One more word of the frame. -/
theorem An.add (h : An M S σ0 R m0 d σ w ex rg i T m) {o : Nat} {x : BitVec 64}
    (hw : WordAt m.dmem (fb m0 + BitVec.ofNat 64 o) 8 x.toNat) : An M S σ0 R m0 d σ w ((o, x) :: ex) rg i T m :=
  ⟨h.fm.add hw, h.rest, h.chunk, h.text, h.regs⟩

/-- One more register. -/
theorem An.addReg (h : An M S σ0 R m0 d σ w ex rg i T m) {r : Reg64} {x : BitVec 64} (hr : reg m r = x) :
    An M S σ0 R m0 d σ w ex ((r, x) :: rg) i T m :=
  ⟨h.fm, h.rest, h.chunk, h.text, fun q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hr
    · exact h.regs q hq⟩

/-- A register's value. -/
theorem An.rv (h : An M S σ0 R m0 d σ w ex rg i T m) {r : Reg64} {x : BitVec 64} (hq : (r, x) ∈ rg) : reg m r = x :=
  h.regs (r, x) hq

/-- **Another text in the same buffer.** -/
theorem An.retext (h : An M S σ0 R m0 d σ w ex rg i T m) {i' : Nat} {T' : List UInt8}
    (ht : BytesAt m.dmem (w.p + BitVec.ofNat 64 i') T') : An M S σ0 R m0 d σ w ex rg i' T' m :=
  ⟨h.fm, h.rest, h.chunk, ht, h.regs⟩

/-- A word of the frame, as a walk loads it. -/
theorem An.load (h : An M S σ0 R m0 d σ w ex rg i T m) {Ws Rs : List Blk} {ret : BitVec 64} {o : Nat}
    {x : BitVec 64} (hq : (o, x) ∈ ex ++ core m0 w) : (Sym.load 0 o 8).eval (fenv m0 Ws Rs m ret) = x :=
  h.fm.fr.load (List.mem_append_left _ hq)

/-- **A stretch that only reads.** -/
theorem An.kp (h : An M S σ0 R m0 d σ w ex rg i T m) {cl : List Reg64} (hk : Kp cl m m1)
    (hc : cl.contains .rsp = false) (hc' : cl.contains .rbp = false)
    (hg : (rg.all fun q ↦ !(cl.contains q.1)) = true) : An M S σ0 R m0 d σ w ex rg i T m1 :=
  ⟨h.fm.kp hk hc hc', by rw [hk.mem]; exact h.rest, by rw [hk.mem]; exact h.chunk, by rw [hk.mem]; exact h.text,
    fun q hq ↦ (hk.regs q.1 (by simpa using List.all_eq_true.mp hg q hq)).trans (h.regs q hq)⟩

/-- **A part of the text**, at a callee's entry. -/
theorem An.cb (h : An M S σ0 R m0 0 σ w ex rg i T m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hT : i + T.length ≤ w.cap) {a n : Nat} (ha : a + n ≤ T.length) :
    CallerBytes σ S' m (w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 a) n := by
  rw [addr_add]
  exact h.fm.blkCb he hS An.memP (by omega)

/-- A callee's entry, in the runtime with the open file. -/
theorem An.ok (h : An M S σ0 R m0 0 σ w ex rg i T m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) :
    CallOk (M.with w.fd w.bs) S' σ [] m :=
  with_ok (h.fm.callOk he hS (L' := w.L) (List.Perm.refl _)) h.rest

/-- None of the function's blocks is in its frame. -/
theorem An.off_frame (h : An M S σ0 R m0 d σ w ex rg i T m) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {a n : Nat}
    (hn : a + n ≤ fsz + 8) {b : Blk} (hb : b ∈ w.L) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ fbs m0 a n q :=
  fun hg ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_off hg
    rw [addr_add] at hq
    exact zone_off_stack he.pre no_blk (frame_scr he.stk hS (by omega)) (h.fm.body.zone _ ⟨b, hb, hq⟩)

end

section
variable [Host] {rt : Runtime} {M : MountInfo rt} {S S' k j : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {R : List Blk}
  {m0 : MachineData} {w : W} {ex ex' : List (Nat × BitVec 64)} {rg rg' : List (Reg64 × BitVec 64)} {i d : Nat}
  {T : List UInt8} {st st2 : MachineState}

/-- **A walk's leaf.** -/
theorem An.leaf (h : An M S σ0 R m0 8 σ w ex rg i T st.data) (hw : w.Ok) (hT : i + T.length ≤ w.cap) {Ws Rs : List Blk}
    {ret : BitVec 64} {lf : Leaf}
    (l : FmLeaf rt S σ0 R m0 σ w.L (ex' ++ core m0 w) st.data Ws (fenv m0 Ws Rs st.data ret) k lf st2)
    (hsp : lf.S.reg .rsp = some (.ptr 0 (d : Int))) (hbp : lf.S.reg .rbp = some (.ptr 0 648))
    (hg : keepG rg' lf.S = true) (hsub : ∀ q ∈ rg', q ∈ rg) : An M S σ0 R m0 d σ w ex' rg' i T st2.data :=
  ⟨l.fm d hsp hbp, l.rest h.rest, l.bytes An.memB (by have := hw.chunk; omega) h.chunk, l.bytes An.memP hT h.text,
    fun q hq ↦ (l.hm.regs q.1 _ (of_decide_eq_true (List.all_eq_true.mp hg q hq))).trans (h.regs q (hsub q hq))⟩

/-- **A call's return** where the callee takes and gives no block. -/
theorem An.back (h : An M S σ0 R m0 0 σ w ex rg i T st.data) (hw : w.Ok) (hT : i + T.length ≤ w.cap)
    {G : BitVec 64 → Prop} (b : Bk rt S k σ0 R m0 (ex' ++ core m0 w) j G w.L st.data σ' w.L st2)
    (hr : M.Rest σ' st2.data.dmem w.fd w.bs) (hG : ∀ c ∈ w.L, ∀ q, InRange c.1 c.2 q → ¬ G q)
    (hg : (rg.all fun q ↦ calleeSaved q.1) = true) :
    st2.pc = Host.addrOf (k + j) ∧ An M S σ0 R m0 8 σ' w ex' rg i T st2.data :=
  ⟨b.pc, b.fm, hr,
    bytes_keep (h.fm.blkRd An.memB).2 (by have := hw.chunk; omega) h.chunk fun q hq ↦
      b.blk _ An.memB q hq (hG _ An.memB q hq),
    bytes_keep (h.fm.blkRd An.memP).2 hT h.text fun q hq ↦ b.blk _ An.memP q hq (hG _ An.memP q hq),
    fun q hq ↦ (b.sv q.1 (List.all_eq_true.mp hg q hq)).trans (h.regs q hq)⟩

/-- **A call that leaves the runtime and the frame alone.** -/
theorem An.call (h : An M S σ0 R m0 0 σ w ex rg i T st.data) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hw : w.Ok)
    (hT : i + T.length ≤ w.cap) (hret : retOf st.data = Host.addrOf (k + j)) (hpc : st2.pc = retOf st.data)
    (hr : rspOf st2.data = rspOf st.data + 8#64) (e : Eff (M.with w.fd w.bs) S' σ σ' NoG [] [] st.data st2.data)
    (hks : keptOk (ex ++ core m0 w) = true) (hg : (rg.all fun q ↦ calleeSaved q.1) = true) :
    st2.pc = Host.addrOf (k + j) ∧ An M S σ0 R m0 8 σ' w ex rg i T st2.data := by
  obtain ⟨e, hr'⟩ := with_eff e
  exact h.back hw hT (h.fm.ret0 he hS hret hpc hr e (List.Perm.refl _) hks) hr' (fun _ _ _ _ h ↦ h) hg

/-- **A call that writes the `n` bytes from `a` of the frame.** -/
theorem An.callF (h : An M S σ0 R m0 0 σ w ex rg i T st.data) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hw : w.Ok)
    (hT : i + T.length ≤ w.cap) (hret : retOf st.data = Host.addrOf (k + j)) (hpc : st2.pc = retOf st.data)
    (hr : rspOf st2.data = rspOf st.data + 8#64) {a n : Nat}
    (e : Eff (M.with w.fd w.bs) S' σ σ' (fbs m0 a n) [] [] st.data st2.data)
    (hsub : ∀ q ∈ ex', q ∈ ex) (hks : keptOk (ex' ++ core m0 w) = true) (hn : 0 < n) (ha : a + n ≤ fsz)
    (hf : freeOf (ex' ++ core m0 w) a n = true) (hg : (rg.all fun q ↦ calleeSaved q.1) = true) :
    st2.pc = Host.addrOf (k + j) ∧ An M S σ0 R m0 8 σ' w ex' rg i T st2.data := by
  obtain ⟨e, hr'⟩ := with_eff e
  refine h.back hw hT (h.fm.retF he hS hret hpc hr e (List.Perm.refl _) (fun q hq ↦ ?_) hks hn ha hf) hr'
    (fun c hc q hq ↦ h.off_frame he (by omega) (by omega) hc hq) hg
  exact (List.mem_append.mp hq).elim (fun hq ↦ List.mem_append_left _ (hsub q hq)) (List.mem_append_right _)

/-! ## The callees that read a text -/

omit [Host] in
/-- What `memchr_aligned` says, in the text. -/
theorem noByte_free {d : DataMem} {b : BitVec 64} (ht : TextAt d b T) {a n x : Nat} (hx : x < 256)
    (ha : a + n ≤ T.length) (h : NoByte d (b + BitVec.ofNat 64 a) x n) : Free T (UInt8.ofNat x) a (a + n) :=
  fun j h1 h2 hj ↦ by
    have h3 := ht.get (i := j) (by omega)
    rw [hj] at h3
    refine h (j - a) (by omega) (UInt8.ofNat x) ?_ (by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx])
    rw [addr_add, show a + (j - a) = j by omega]
    exact h3

/-- The constant of a callee's word test. -/
theorem An.pool (h : An M S σ0 R m0 0 σ w ex rg i T st.data) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {l : Label}
    (hl : (l, 16) ∈ topoImageCallees) (h16 : l ∈ topoAligned16)
    (hv : (l, 0x0101010101010100, 0x0101010101010100) ∈ topoVectors) : SwarPool σ S' st.data l := by
  have hr := callee_img hl
  obtain ⟨v1, v2⟩ := he.img.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hv
  refine ⟨⟨h.fm.cb he hS (he.img_cb hr), he.img.2.2.2.2.1 l h16⟩, ?_, ?_⟩
  · have := he.img_word h.fm.body hr (o := 0) (n := 8) (v := 0x0101010101010100) (show 0 + 8 ≤ 16 by decide) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact v1)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · exact he.img_word h.fm.body hr (o := 8) (n := 8) (v := 0x0101010101010100) (show 8 + 8 ≤ 16 by decide) v2

/-- **`memchr_aligned` on the text from `a` on**: no byte `x`, or the first one. -/
theorem An.memchr (h : An M S σ0 R m0 0 σ w ex rg i T st.data) (hD : ∀ rt', MemchrSpec rt' S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hw : w.Ok) (hT : i + T.length ≤ w.cap)
    (hpc : st.pc = Kraken.label! memchrLabel ∧ retOf st.data = Host.addrOf (k + j)) {x a : Nat} (hx : x < 256)
    (hdi : reg st.data .rdi = BitVec.ofNat 64 x)
    (hsi : reg st.data .rsi = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 a)
    (hdx : reg st.data .rdx = BitVec.ofNat 64 (T.length - a)) (h16 : a + 16 ≤ T.length)
    (hks : keptOk (ex ++ core m0 w) = true) (hg : (rg.all fun q ↦ calleeSaved q.1) = true) {Q : MachineState → Prop}
    (stop : ∀ st', TopoStop st' → Q st')
    (cont : ∀ st', st'.pc = Host.addrOf (k + j) → An M S σ0 R m0 8 σ w ex rg i T st'.data →
      ((reg st'.data .rax = 0#64 ∧ Free T (UInt8.ofNat x) a T.length) ∨
        (reg st'.data .rax = 1#64 ∧ ∃ r, a + r < T.length ∧ reg st'.data .rdx = BitVec.ofNat 64 r ∧
          T[a + r]? = some (UInt8.ofNat x) ∧ Free T (UInt8.ofNat x) a (a + r))) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hcap := h.cap_lt
  have ht := h.txt hT
  have hn : (reg st.data .rdx).toNat = T.length - a := by rw [hdx, nlit (by omega)]
  have hxn : (reg st.data .rdi).toNat % 256 = x := by rw [hdi, nlit (by omega), Nat.mod_eq_of_lt hx]
  refine Eventually.bind (stop_apply (hD (M.with w.fd w.bs) σ) hpc.1 ⟨h.ok he hS, by
    rw [hsi, hn]; exact h.cb he hS hT (by omega), by omega,
    h.pool he hS (l := memchrPool) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩) fun st2 hq ↦ ?_
  rcases hq with ⟨p1, p2, e, hr⟩ | hq
  rotate_left
  · exact .done _ (stop st2 hq)
  obtain ⟨h1, h2⟩ := h.call he hS hw hT hpc.2 p1 p2 e hks hg
  rw [hxn, hsi, hn] at hr
  refine cont st2 h1 h2 (hr.imp (fun ⟨r1, r2⟩ ↦ ⟨r1, ?_⟩) fun ⟨r1, r2, ⟨b, r3, r4⟩, r5⟩ ↦
    ⟨r1, (reg st2.data .rdx).toNat, by omega, (ofNat_self _).symm, ?_, ?_⟩)
  · have := noByte_free ht hx (by omega) r2
    rwa [show a + (T.length - a) = T.length by omega] at this
  · rw [← ht.get (by omega), ← addr_add, ofNat_self, r3, ← r4, UInt8.ofNat_toNat]
  · exact noByte_free ht hx (by omega) r5

end

/-! ## `from_utf8`'s answer -/

/-- **Bytes that `from_utf8` accepts are characters' bytes.** -/
theorem utf8_chars {bs : List UInt8} (h : (String.fromUTF8? ⟨bs.toArray⟩).isSome) :
    ∃ cs : List Char, bs = cs.flatMap String.utf8EncodeChar := by
  unfold String.fromUTF8? at h
  split at h
  · rename_i hv
    obtain ⟨cs, hc⟩ := hv
    refine ⟨cs, ?_⟩
    have h1 := congrArg (fun b : ByteArray ↦ b.data.toList) hc
    simpa [List.utf8Encode] using h1
  · cases h

/-- The high half of a word. -/
theorem word_high {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 2 ^ 64) :
    WordAt d (a + BitVec.ofNat 64 4) 4 (v / 2 ^ 32) := by
  refine wordAt_of_digits (by omega) fun i hi ↦ ?_
  rw [addr_add, h.byte (i := 4 + i) (by omega), Nat.pow_add, ← Nat.div_div_eq_div_mul,
    show (2 : Nat) ^ 32 = 256 ^ 4 by decide]

end

end ProverAsm.Runtime.Topo.Mount
