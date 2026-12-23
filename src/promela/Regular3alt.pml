#ifndef __ALGORITHMS_PML__
#define __ALGORITHMS_PML__
#  define ALGO_NAME      "ALGO_SYNTH_Regular3alt"
#  define Algorithm(o,c) Alg_Synth(o,c)
#  define MAX_COLOR      (4)
#  define NUM_COLORS     (3)
/* A structurally different 3-colour solution: the TO_HALF moves are attached
   to RED (two of them) and there is a single TO_OTHER, on (YELLOW, WHITE). */
inline Alg_Synth(obs, command)
{
command.move = STAY;
command.new_color = obs.color.me;
if
    :: (obs.color.me == WHITE) ->
    if
        :: (obs.color.other == WHITE) -> command.new_color = RED
        :: (obs.color.other == RED)   -> command.new_color = YELLOW
        :: else -> skip
    fi
    :: (obs.color.me == RED) ->
    if
        :: (obs.color.other == RED)    -> command.new_color = YELLOW; command.move = TO_HALF
        :: (obs.color.other == YELLOW) -> command.new_color = WHITE;  command.move = TO_HALF
        :: else -> skip
    fi
    :: (obs.color.me == YELLOW) ->
    if
        :: (obs.color.other == WHITE)  -> command.move = TO_OTHER
        :: (obs.color.other == YELLOW) -> command.new_color = WHITE
        :: else -> skip
    fi
    :: else -> command.new_color = WHITE
fi
}
#endif
