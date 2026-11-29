"""Find stopping certificates for the first N positive labels of A064537."""

import argparse


def direct_position(label):
    position = label
    stage = 1
    while position > stage:
        if position <= 2 * stage:
            position += stage
        elif position <= 3 * stage:
            position -= stage
        stage += 1
    return position


def accelerated_position(label, max_steps):
    if label < 12:
        return direct_position(label), 0

    scalar = 2 * label - (label + 2) // 3 + 1
    for transitions in range(max_steps + 1):
        quotient, residue = divmod(scalar, 3)
        if residue == 0:
            return quotient, transitions
        scalar = 5 * quotient + (3 if residue == 2 else 0)
    raise ValueError(f"No stopping witness within {max_steps} transitions for {label}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound', type=int, nargs='?', default=1_000_000)
    parser.add_argument('--max-steps', type=int, default=1000)
    args = parser.parse_args()
    if args.bound < 1 or args.max_steps < 0:
        parser.error('bound must be positive and max-steps must be nonnegative')

    largest_position = (0, 0)
    most_transitions = 0
    for label in range(1, args.bound + 1):
        position, transitions = accelerated_position(label, args.max_steps)
        if label < 1500 and position < 150_000:
            assert position == direct_position(label), label
        largest_position = max(largest_position, (position, label))
        most_transitions = max(most_transitions, transitions)

    position, label = largest_position
    print(f'Every label from 1 through {args.bound:,} has a stopping witness.')
    print(f'Largest final position: {position:,} (label {label:,}).')
    print(f'Maximum accelerated transitions: {most_transitions}.')


if __name__ == '__main__':
    main()
